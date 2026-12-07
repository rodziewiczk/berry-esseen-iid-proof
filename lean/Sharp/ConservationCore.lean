module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith

/-! The conservation identity bounds two quantities at once: the defect
of the law and the squared displacement of the raw threshold. Dividing by
the sample size leaves only the Gaussian exponent dependent on that size.
The coefficient 1/15 instead comes from the density bound (2/5)/6. -/

@[expose] public section
noncomputable section
namespace Sharp.ConservationBudget

def densityFloorAt (n radius : ℝ) : ℝ := max 0 (1-radius^2/(2*n))

def feedback (eta rho defectCap : ℝ) : ℝ :=
  let b := 4095/10000*rho-defectCap/15
  if 0 ≤ b then eta*b else b

theorem density_floor_at {n H radius : ℝ} (hn : 0 < n) (h : |H| ≤ radius) :
    0 ≤ densityFloorAt n radius ∧ densityFloorAt n radius ≤ Real.exp (-(H^2/(2*n))) := by
  have sq := pow_le_pow_left₀ (abs_nonneg H) h 2
  rw [sq_abs] at sq
  have q := div_le_div_of_nonneg_right sq (by positivity : 0 ≤ 2*n)
  exact ⟨le_max_left _ _,max_le (Real.exp_pos _).le
    (by linarith only [Real.add_one_le_exp (-(H^2/(2*n))),q])⟩

structure BalanceAt (n C CE rho phi D H remainder loss : ℝ) : Prop where
  identity : remainder = n*(C-CE)*rho+n*CE*rho*(1-Real.exp (-(H^2/(2*n))))+
    n*phi*Real.exp (-(H^2/(2*n)))*D/6+loss
  score : CE ≤ C
  esseen : 4095/10000 ≤ CE
  moment : 0 ≤ rho
  density : 997/2500 ≤ phi ∧ phi ≤ 2/5
  defect : 0 ≤ D
  loss_nonneg : 0 ≤ loss
  index_pos : 0 < n

variable {n C CE rho phi D H remainder loss : ℝ}

theorem BalanceAt.remainder_nonneg (b : BalanceAt n C CE rho phi D H remainder loss) :
    0 ≤ remainder := by
  have ce : 0 ≤ CE := (by norm_num : (0:ℝ) ≤ 4095/10000).trans b.esseen
  have e : Real.exp (-(H^2/(2*n))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg H) (by linarith only [b.index_pos])))
  have φ : 0 ≤ phi := (by norm_num : (0:ℝ) ≤ 997/2500).trans b.density.1
  have score := sub_nonneg.mpr b.score
  have phase := sub_nonneg.mpr e
  obtain ⟨eq,_,_,hm,_,hd,hl,hn⟩ := b
  rw [eq]
  positivity

private theorem BalanceAt.normalized (b : BalanceAt n C CE rho phi D H remainder loss) :
    remainder/n = (C-CE)*rho + phi*D/6 +
      (1-Real.exp (-(H^2/(2*n))))*(CE*rho-phi*D/6) + loss/n := by
  rw [b.identity]
  field_simp [b.index_pos.ne']
  ring

theorem BalanceAt.first (b : BalanceAt n C CE rho phi D H remainder loss)
    (small : remainder < n*C*rho) : (997/15000)*n*D ≤ remainder := by
  let e := Real.exp (-(H^2/(2*n)))
  have w₀ : 0 ≤ H^2/(2*n) := div_nonneg (sq_nonneg H) (by linarith only [b.index_pos])
  have nonneg : 0 ≤ 1-e := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr w₀))
  have id := b.normalized
  change remainder/n = (C-CE)*rho + phi*D/6 + (1-e)*(CE*rho-phi*D/6) + loss/n at id
  have small' : remainder/n < C*rho := (div_lt_iff₀ b.index_pos).mpr (by linarith only [small])
  have loss' := div_nonneg b.loss_nonneg b.index_pos.le
  have sign : 0 < CE*rho-phi*D/6 := by
    by_contra! h
    nlinarith only [small',id,loss',mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ e from (Real.exp_pos _).le) h]
  have paid : (997/15000)*D ≤ remainder/n := by
    nlinarith only [id,loss',mul_nonneg (sub_nonneg.mpr b.score) b.moment,
      mul_nonneg nonneg sign.le,mul_le_mul_of_nonneg_right b.density.1 b.defect]
  linarith only [(le_div_iff₀ b.index_pos).mp paid]

theorem BalanceAt.refine (bal : BalanceAt n C CE rho phi D H remainder loss)
    {radius d : ℝ} (h : |H| ≤ radius) (paid : D ≤ d) :
    (997/15000)*n*D + feedback (densityFloorAt n radius) rho d*H^2/2 ≤ remainder := by
  let w := H^2/(2*n)
  let e := Real.exp (-w)
  let b := 4095/10000*rho-d/15
  have w₀ : 0 ≤ w := div_nonneg (sq_nonneg H) (by linarith only [bal.index_pos])
  have e₀ : 0 < e := Real.exp_pos _
  have e₁ : e ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr w₀)
  have lo : w*e ≤ 1-e := by
    have t := mul_le_mul_of_nonneg_right (Real.add_one_le_exp w) e₀.le
    have inv : Real.exp w*e = 1 := by rw [←Real.exp_add]; simp
    linarith only [t,inv]
  have hi : 1-e ≤ w := by linarith only [Real.add_one_le_exp (-w)]
  have coeff : b ≤ CE*rho-phi*D/6 := by
    dsimp [b]
    linarith only [mul_le_mul_of_nonneg_right bal.esseen bal.moment,
      mul_le_mul_of_nonneg_right bal.density.2 bal.defect,paid]
  have part : feedback (densityFloorAt n radius) rho d*w ≤ (1-e)*b := by
    unfold feedback
    change (if 0 ≤ b then densityFloorAt n radius*b else b)*w ≤ _
    split_ifs with sign
    · have bounded := (mul_le_mul_of_nonneg_left (density_floor_at bal.index_pos h).2 w₀).trans lo
      nlinarith only [mul_le_mul_of_nonneg_right bounded sign]
    · nlinarith only [mul_le_mul_of_nonpos_right hi (le_of_not_ge sign)]
  have phase := part.trans (mul_le_mul_of_nonneg_left coeff (sub_nonneg.mpr e₁))
  have id := bal.normalized
  change remainder/n = (C-CE)*rho + phi*D/6 + (1-e)*(CE*rho-phi*D/6) + loss/n at id
  have total : (997/15000)*D + feedback (densityFloorAt n radius) rho d*w ≤ remainder/n := by
    nlinarith only [id,phase,div_nonneg bal.loss_nonneg bal.index_pos.le,
      mul_nonneg (sub_nonneg.mpr bal.score) bal.moment,
      mul_le_mul_of_nonneg_right bal.density.1 bal.defect]
  have units : w*n = H^2/2 := by dsimp [w]; field_simp [bal.index_pos.ne']
  calc
    _ = ((997/15000)*D + feedback (densityFloorAt n radius) rho d*w)*n := by
      rw [show feedback (densityFloorAt n radius) rho d*H^2/2 =
        feedback (densityFloorAt n radius) rho d*(H^2/2) by ring, ← units]
      ring
    _ ≤ _ := (le_div_iff₀ bal.index_pos).mp total

end Sharp.ConservationBudget
