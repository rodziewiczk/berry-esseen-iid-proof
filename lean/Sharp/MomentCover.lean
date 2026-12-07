module

public import Sharp.RationalRange
public import BerryEsseen.Analysis.PolynomialMomentFeasibility

/-! The starting grid for the absolute third moment ρ, signed second
moment β and signed third moment γ of the same standardized marginal. -/

@[expose] public section
open BerryEsseen MeasureTheory
namespace Sharp

structure SignedBand where
  beta : RationalRange
  gamma : RationalRange
  leftRadius : ℚ
  rightRadius : ℚ

structure MomentBand where
  rho : RationalRange
  betaRadius : ℚ
  signs : List SignedBand

/-- A lower bound on γ over a β-interval uses its lower endpoint.
Using -β and -γ gives the bound on the other sign. -/
def signFloor (r b lower : ℚ) : Bool :=
  decide (-1 < b ∧ b < 1 ∧ (lower ≤ -r ∨
    (lower+r)^2*(1-b) ≤ (1+b)^3))

private theorem signFloor_sound {r b lower : ℚ} (check : signFloor r b lower)
    {ρ β γ : ℝ} (hr : ρ ≤ r) (hb : (b:ℝ) ≤ β)
    (hs : 0 ≤ ρ+γ) (poly : (1+β)^3 ≤ (ρ+γ)^2*(1-β)) :
    (lower:ℝ) ≤ γ := by
  obtain ⟨hb0,hb1,alternative⟩ := of_decide_eq_true check
  have b0 : (-1:ℝ) < b := by exact_mod_cast hb0
  have b1 : (b:ℝ) < 1 := by exact_mod_cast hb1
  rcases alternative with easy | price
  · have : (lower:ℝ) ≤ -r := by exact_mod_cast easy
    linarith
  have numeric : ((lower:ℝ)+r)^2*(1-b) ≤ (1+b)^3 := by exact_mod_cast price
  have left := pow_le_pow_left₀ (a := 1+(b:ℝ)) (by linarith) (show 1+(b:ℝ) ≤ 1+β by linarith) 3
  have right := mul_le_mul_of_nonneg_left (sub_le_sub_left hb 1) (sq_nonneg (ρ+γ))
  by_contra! h
  have sq := pow_lt_pow_left₀ (show ρ+γ < (r:ℝ)+lower by linarith) hs (by decide : 2 ≠ 0)
  have strict := mul_lt_mul_of_pos_right sq (sub_pos.mpr b1)
  nlinarith only [numeric,left,poly,right,strict]

def SignedBand.check (s : SignedBand) (r : ℚ) : Bool :=
  signFloor r s.beta.lo s.gamma.lo && signFloor r (-s.beta.hi) (-s.gamma.hi)

def MomentBand.check (m : MomentBand) : Bool :=
  let R := m.rho.hi
  let B := m.betaRadius
  decide (0 ≤ B ∧ B < 1 ∧ R^2*(1-B^2) ≤ (1+B^2)^2) &&
    coversRange SignedBand.beta (-B) B m.signs &&
    m.signs.all (fun s => s.check R)

private theorem beta_radius {R B ρ β : ℝ} (hr : 0 ≤ ρ) (hr' : ρ ≤ R)
    (hb : |β| < 1) (hB : 0 ≤ B)
    (box : R^2*(1-B^2) ≤ (1+B^2)^2)
    (law : (1+β^2)^2 ≤ ρ^2*(1-β^2)) : |β| ≤ B := by
  by_contra! h
  have absSq := pow_lt_pow_left₀ h hB (by decide : 2 ≠ 0)
  rw [sq_abs] at absSq
  have d := sq_lt_sq' (abs_lt.mp hb).1 (abs_lt.mp hb).2
  have lhs := pow_lt_pow_left₀ (show 1+B^2 < 1+β^2 by linarith only [absSq])
    (by positivity : 0 ≤ 1+B^2) (by decide : 2 ≠ 0)
  have rhs := mul_le_mul (pow_le_pow_left₀ hr hr' 2) (sub_le_sub_left absSq.le 1)
    (show 0 ≤ 1-β^2 by nlinarith only [d]) (sq_nonneg R)
  linarith only [box,law,lhs,rhs]

theorem MomentBand.sound {m : MomentBand} (check : m.check)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hr : m.rho.Contains (thirdAbsoluteMoment P)) :
    ∃ s ∈ m.signs, s.beta.Contains (signedSecondMoment P) ∧ s.gamma.Contains (thirdSignedMoment P) := by
  obtain ⟨⟨header,chain⟩,rows⟩ := Bool.and_eq_true_iff.mp check |>.imp_left Bool.and_eq_true_iff.mp
  obtain ⟨nonneg,_,numeric⟩ := of_decide_eq_true header
  have rad := beta_radius hP.thirdAbsoluteMoment_pos.le hr.2 hP.abs_signedSecondMoment_lt_one
    (B := (m.betaRadius:ℝ)) (by exact_mod_cast nonneg) (by exact_mod_cast numeric) hP.beta_moment_polynomial
  obtain ⟨s,mem,b⟩ := coversRange_sound _ chain (v := signedSecondMoment P)
    (by simpa only [Set.mem_Icc,Rat.cast_neg] using abs_le.mp rad)
  obtain ⟨pos,neg⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp rows s mem)
  have moments := hP.rho_add_sub_gamma_pos
  have low := signFloor_sound pos hr.2 b.1 moments.1.le hP.pos_gamma_moment_polynomial
  have high := signFloor_sound neg hr.2 (β := -signedSecondMoment P) (γ := -thirdSignedMoment P)
    (by simpa only [Rat.cast_neg] using neg_le_neg b.2)
    (by linarith only [moments.2]) (by simpa only [← sub_eq_add_neg,sub_neg_eq_add] using hP.neg_gamma_moment_polynomial)
  rw [Rat.cast_neg] at high
  exact ⟨s,mem,b,low,by linarith only [high]⟩

/-- The source checker divides each skew interval into fourteen equal
pieces. Closed endpoints allow any incident piece at a subdivision point. -/
def RationalRange.fourteenth (r : RationalRange) (i : Fin 14) : RationalRange :=
  let w := (r.hi-r.lo)/14
  ⟨r.lo+(i.val:ℚ)*w, r.lo+((i.val:ℚ)+1)*w⟩

private theorem interval_steps {a w x : ℝ} (lo : a ≤ x) (n : ℕ)
    (hi : x ≤ a+(n+1)*w) : ∃ i : Fin (n+1),
      a+(i.val:ℝ)*w ≤ x ∧ x ≤ a+((i.val:ℝ)+1)*w := by
  induction n with
  | zero => exact ⟨0,by simpa using lo,by simpa using hi⟩
  | succ n ih =>
    by_cases inEarlier : x ≤ a+((n:ℝ)+1)*w
    · obtain ⟨i,h⟩ := ih inEarlier
      exact ⟨i.castSucc,h⟩
    · exact ⟨Fin.last (n+1),by simpa using (le_of_not_ge inEarlier),by simpa using hi⟩

theorem RationalRange.exists_fourteenth {r : RationalRange} {x : ℝ} (hx : r.Contains x) :
    ∃ i : Fin 14, (r.fourteenth i).Contains x := by
  let w := ((r.hi:ℝ)-r.lo)/14
  obtain ⟨i,h⟩ := interval_steps (w := w) hx.1 13
    (by dsimp only [w]; norm_num; linarith only [hx.2])
  exact ⟨i,by simpa only [RationalRange.Contains,Set.mem_Icc,RationalRange.fourteenth,
    Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_sub,Rat.cast_ofNat,Rat.cast_natCast,
    Rat.cast_one,w] using h⟩

/-- The three moments belong to the same signed probability cell. -/
theorem momentGrid_placement {bands : List {m : MomentBand // m.check = true}}
    (coverage : coversRange (fun m => m.val.rho) 1 (7361/4000) bands) {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (cap : thirdAbsoluteMoment P ≤ 7361/4000) :
    ∃ m ∈ bands, ∃ s ∈ m.val.signs, ∃ i : Fin 14,
      m.val.rho.Contains (thirdAbsoluteMoment P) ∧ s.beta.Contains (signedSecondMoment P) ∧
      (s.gamma.fourteenth i).Contains (thirdSignedMoment P) := by
  obtain ⟨m,hm,r⟩ := coversRange_sound _ coverage (v := thirdAbsoluteMoment P)
    (by norm_num only [Rat.cast_one,Rat.cast_div,Rat.cast_ofNat,Set.mem_Icc]; exact ⟨hP.thirdAbsoluteMoment_ge_one,cap⟩)
  obtain ⟨s,hs,b,g⟩ := MomentBand.sound m.property hP r
  obtain ⟨i,hi⟩ := RationalRange.exists_fourteenth g
  exact ⟨m,hm,s,hs,i,r,b,hi⟩

end Sharp
