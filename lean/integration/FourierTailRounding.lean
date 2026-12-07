module

public import Sharp.FourierTailPrices
public import integration.FourierGaussianTail

/-! Outward rounding for the high-frequency integral. The scaled
exponential has its maximum at twice its argument equal to one. -/

@[expose] public section
noncomputable section
open BerryEsseen MeasureTheory Set
namespace Sharp.HighFrequency

theorem sqrt_upper {x : ℚ} (hx : 0 ≤ x) : Real.sqrt (x:ℝ) ≤ (RationalRoot.upper x:ℝ) := by
  have root := RationalRoot.brackets hx
  exact (Real.sqrt_le_left (by exact_mod_cast root.2.2.1.le)).mpr (by exact_mod_cast root.2.2.2.le)

theorem exponential_sound {x : ℚ} (hx : 0 ≤ x) : Real.exp (-(x:ℝ)) ≤ (exponential x:ℝ) := by
  let y := down (min 64 x) (10^6)
  let s := ∑ j ∈ Finset.range 45, y^j/(j.factorial:ℚ)
  have hy : 0 ≤ y := by
    change (0:ℚ) ≤ (⌊min 64 x*(10^6:ℕ)⌋:ℚ)/(10^6:ℕ)
    apply div_nonneg _ (by positivity)
    exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg (le_min (by norm_num) hx) (by positivity))
  have yx : y ≤ x := (down_le (min 64 x) (by decide : 0 < 10^6)).trans (min_le_right _ _)
  have one : 1 ≤ s := by
    have h := Finset.single_le_sum (f:=fun j : ℕ => y^j/(j.factorial:ℚ))
      (s:=Finset.range 45) (fun j _ => by positivity) (show 0 ∈ Finset.range 45 by decide)
    simpa [s] using h
  have pos : (0:ℝ) < s := by exact_mod_cast (lt_of_lt_of_le zero_lt_one one)
  have sum : (s:ℝ) ≤ Real.exp (x:ℝ) := by
    have partialSum := Real.sum_le_exp_of_nonneg (by exact_mod_cast hy : (0:ℝ) ≤ y) 45
    apply le_trans (b:=Real.exp (y:ℝ)) _ (Real.exp_le_exp.mpr (by exact_mod_cast yx))
    simpa [s] using partialSum
  rw [Real.exp_neg,←one_div]
  exact (one_div_le_one_div_of_le pos sum).trans
    (by exact_mod_cast le_up (1/s) (by decide : 0 < 10^13))

private theorem global_decay {n : ℕ} (hn : 0 < n) {r l : ℝ} (hr : 0 ≤ r) (hl : 0 < l) (lowerSq : l^2 ≤ 16/3*r) :
    Real.sqrt (n:ℝ)*Real.exp (-((n:ℝ)*r)) ≤ 1/l := by
  have e : (8/3:ℝ) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1) 4
    norm_num [Finset.sum_range_succ,Nat.factorial] at h ⊢
    exact h
  have tangent : (2*(n:ℝ))*r ≤ Real.exp ((2*(n:ℝ))*r-1) := by linarith only [Real.add_one_le_exp ((2*(n:ℝ))*r-1)]
  have both := mul_le_mul e tangent (by positivity : 0 ≤ (2*(n:ℝ))*r) (Real.exp_pos 1).le
  rw [←Real.exp_add,show 1+((2*(n:ℝ))*r-1)=(2*(n:ℝ))*r by ring] at both
  have squared : (Real.sqrt (n:ℝ)*l)^2 ≤ Real.exp ((n:ℝ)*r)^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity : (0:ℝ) ≤ (n:ℝ)),sq (Real.exp _),←Real.exp_add]
    rw [show (n:ℝ)*r+(n:ℝ)*r=(2*(n:ℝ))*r by ring]
    linarith only [both,mul_le_mul_of_nonneg_left lowerSq (Nat.cast_nonneg (α:=ℝ) n)]
  have root := le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Real.exp_pos _).le squared
  rw [Real.exp_neg,←div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) hl]
  simpa using root

theorem decay_sound {n : ℕ} (hn : 0 < n) {r : ℚ} (hr : 0 ≤ r) : Real.sqrt (n:ℝ)*Real.exp (-((n:ℝ)*(r:ℝ))) ≤ (decayAt n r:ℝ) := by
  unfold decayAt
  split
  · push_cast
    exact mul_le_mul (by simpa using sqrt_upper (x:=(n:ℚ)) (by positivity))
      (by simpa using exponential_sound (x:=(n:ℚ)*r) (by positivity))
      (Real.exp_pos _).le (by exact_mod_cast (RationalRoot.brackets (x:=(n:ℚ)) (by positivity)).2.2.1.le)
  · dsimp only
    split
    · rename_i h
      push_cast
      apply global_decay hn (by exact_mod_cast hr) (by exact_mod_cast h)
      have lower := (Rat.cast_le (K:=ℝ)).mpr (RationalRoot.brackets (x:=16/3*r) (by positivity)).2.1
      push_cast at lower
      exact lower
    · have r₀ : (0:ℝ) ≤ r := by exact_mod_cast hr
      have h := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)) r₀))
      exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) h).trans (by simpa using sqrt_upper (x:=(n:ℚ)) (by positivity))

theorem gaussian_price {n : ℕ} (hn : 0 < n) {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x^4) (P:Measure ℝ)) {M : ℚ} (four : fourthMoment P ≤ (M:ℝ)) :
    Real.sqrt (n:ℝ)*(∫ t in Ioi (LowFrequency.cutoff:ℝ), ‖edgeworthCharFun P n t‖/t^3) ≤ (gaussianAt n M:ℝ) := by
  let b := LowFrequency.cutoff
  have hb : (0:ℝ) < (b:ℝ) := by norm_num [b,LowFrequency.cutoff]
  have M₀ : 0 ≤ M-1 := by
    have h := law.one_le_fourthMoment h4
    exact_mod_cast (sub_nonneg.mpr (h.trans four))
  have root := sqrt_upper M₀
  push_cast at root
  have estimate := mul_le_mul_of_nonneg_left (gaussian_tail hn law h4 four hb) (Real.sqrt_nonneg (n:ℝ))
  apply estimate.trans
  rw [←mul_assoc]
  dsimp only [gaussianAt,tailFactor,highTailRationalL]
  push_cast
  have e := decay_sound hn (r:=b^2/2) (by positivity)
  push_cast at e
  change Real.sqrt (n:ℝ) * Real.exp (-((n:ℝ)/2)*(b:ℝ)^2) * _ ≤ (decayAt n (b^2/2):ℝ) * _
  apply mul_le_mul _ _ (by positivity) ((by positivity : 0 ≤ Real.sqrt (n:ℝ)*Real.exp (-((n:ℝ)*((b:ℝ)^2/2)))).trans e)
  · rw [show -((n:ℝ)/2)*(b:ℝ)^2= -((n:ℝ)*((b:ℝ)^2/2)) by ring]
    exact e
  · rw [show (n:ℝ)/2*(b:ℝ)^2 = (n:ℝ)*(b:ℝ)^2/2 by ring]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right root (by positivity : 0 ≤ 6*(b:ℝ)))

end Sharp.HighFrequency
