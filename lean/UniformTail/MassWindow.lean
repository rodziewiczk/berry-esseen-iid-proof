module

public import UniformTail.IncomingMass
public import Sharp.RationalRange
public import Sharp.ProfileGeometry

/-! A rational test for the uniform incoming-mass bound. Multiplication by
the positive denominator lets the checker keep rational arithmetic exact. -/

@[expose] public section
open BerryEsseen MeasureTheory Sharp.IidCounts
namespace Sharp.UniformTail

structure MassWindow where
  floor : ℕ
  probability : RationalRange
  deltaLo : ℚ
  ratio : ℚ

def MassWindow.check (w : MassWindow) : Bool :=
  let l := w.probability.lo
  let h := w.probability.hi
  let d := w.deltaLo
  let a := (w.floor:ℚ)*l+d+1
  decide (0 ≤ l ∧ h < 1 ∧ h-d ≤ 2 ∧ 0 < a ∧ 1 ≤ w.ratio ∧
    h-d-1 ≤ (w.ratio-1)*(a*(1-h)))

theorem MassWindow.bounds_mass {w : MassWindow} (test : w.check) {n k j : ℕ} {p : ℝ}
    (hn : w.floor ≤ n) (prob : w.probability.Contains p)
    (offset : (w.deltaLo:ℝ) ≤ k-(n:ℝ)*p) (kj : k ≤ j) (jn : j ≤ n) :
    binomialMass n j p ≤ w.ratio * binomialMass n k p := by
  obtain ⟨hl,hh,spread,a,one,price⟩ := of_decide_eq_true test
  let l : ℝ := w.probability.lo
  let h : ℝ := w.probability.hi
  let d : ℝ := w.deltaLo
  let R : ℝ := w.ratio
  have lpos : 0 ≤ l := by dsimp [l]; exact_mod_cast hl
  have hlt : h < 1 := by dsimp [h]; exact_mod_cast hh
  have aPos : 0 < (w.floor:ℝ)*l+d+1 := by dsimp [l,d]; exact_mod_cast a
  have small : h-d ≤ 2 := by dsimp [h,d]; exact_mod_cast spread
  have above : 1 ≤ R := by dsimp [R]; exact_mod_cast one
  have gap : h-d-1 ≤ (R-1)*(((w.floor:ℝ)*l+d+1)*(1-h)) := by
    dsimp [h,d,l,R]; exact_mod_cast price
  have den := mul_pos aPos (sub_pos.mpr hlt)
  have excess := max_le (mul_nonneg (sub_nonneg.mpr above) den.le) gap
  have rounded : incomingFactor w.floor l h d ≤ R := by
    unfold incomingFactor
    linarith only [(div_le_iff₀ den).mpr excess]
  have hp := lpos.trans prob.1
  have hq := sub_pos.mpr (prob.2.trans_lt hlt)
  have mass : 0 ≤ binomialMass n k p := by unfold binomialMass; positivity
  exact (incoming_mass_le hn lpos prob.1 prob.2 hlt offset small aPos kj jn).trans
    (mul_le_mul_of_nonneg_right rounded mass)

/-- The polynomial used at an actual jump controls the iid CDF at the same
threshold. No enumeration of sample sizes or of the incoming counts occurs. -/
theorem profile_at_jump {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    {w : MassWindow} (ok : w.check) {n k : ℕ} (hn : w.floor ≤ n) (hnpos : 0 < n)
    (hk : k ≤ n) (prob : w.probability.Contains (p P)) (offset : (w.deltaLo:ℝ) ≤ k-(n:ℝ)*p P)
    {H u c a b A : ℝ} (hc : 0 < c) (coord : (k:ℝ)+u = n*p P + H/gap P)
    (neg : ∀ᵐ x ∂lowerNoise P (gap P), x ≤ a) (pos : ∀ᵐ x ∂upperNoise P (gap P), -b ≤ x)
    (sep : c ≤ 1-(a+b)) (left : ∀ᵐ x ∂lowerNoise P (gap P), |x| ≤ A)
    (right : ∀ᵐ x ∂upperNoise P (gap P), |x| ≤ A)
    {poly : Quartic ℚ} {cuts : ProfileCuts} (tested : staircaseCheck poly w.ratio cuts) :
    closedCDF (normalizedSumLaw P n) (H/Real.sqrt n) - ∑ j ∈ Finset.range (k+1), binomialMass n j (p P) ≤
      binomialMass n k (p P) * Phase.momentCost poly.real (-u/c)
        (scaledMoment P n k c 2) (scaledMoment P n k c 3) (scaledMoment P n k c 4) := by
  have interior := law.real_positive_weight_mem_Ioo
  exact profile_cdf law hnpos hk hc interior.1 le_rfl interior.2 coord neg pos sep left right tested
    (fun j lt le => MassWindow.bounds_mass ok hn prob offset lt.le le)

end Sharp.UniformTail
#print axioms Sharp.UniformTail.profile_at_jump
