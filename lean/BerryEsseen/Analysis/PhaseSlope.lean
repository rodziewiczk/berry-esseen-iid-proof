module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.Linarith

/-!
# Choosing the slope on each side of the phase origin

The paragraph preceding `dc:tail-loss` uses the lower derivative bound for
nonnegative phases and the upper derivative bound for negative phases.
The mean value theorem proves this choice on a closed interval, including
its endpoints. No differentiability at an endpoint is assumed.
-/

@[expose] public section

namespace BerryEsseen

noncomputable section

/-- The slope that gives a lower bound for the phase increment. -/
def phaseSlope (aLow aHigh u : ℝ) : ℝ := if 0 ≤ u then aLow else aHigh

theorem phaseSlope_pos {aLow aHigh u : ℝ} (hLow : 0 < aLow) (hHigh : 0 < aHigh) :
    0 < phaseSlope aLow aHigh u := by
  unfold phaseSlope
  split <;> assumption

/-- Derivative bounds on the interior and continuity on the closed interval
imply the sign-correct linear lower bound, including phase zero and both ends. -/
theorem phaseSlope_mul_le {f : ℝ → ℝ} {r aLow aHigh u : ℝ}
    (hr : 0 ≤ r) (hu : u ∈ Set.Icc (-r) r)
    (hf : ContinuousOn f (Set.Icc (-r) r))
    (hdf : DifferentiableOn ℝ f (Set.Ioo (-r) r))
    (hderiv : ∀ x ∈ Set.Ioo (-r) r, aLow ≤ deriv f x ∧ deriv f x ≤ aHigh)
    (hf0 : f 0 = 0) : phaseSlope aLow aHigh u * u ≤ f u := by
  have hzero : (0 : ℝ) ∈ Set.Icc (-r) r := ⟨neg_nonpos.mpr hr, hr⟩
  have hdiff : DifferentiableOn ℝ f (interior (Set.Icc (-r) r)) := by
    simpa only [interior_Icc] using hdf
  have hlower : ∀ x ∈ interior (Set.Icc (-r) r), aLow ≤ deriv f x := by
    simpa only [interior_Icc] using fun x hx => (hderiv x hx).1
  have hupper : ∀ x ∈ interior (Set.Icc (-r) r), deriv f x ≤ aHigh := by
    simpa only [interior_Icc] using fun x hx => (hderiv x hx).2
  by_cases hu0 : 0 ≤ u
  · have h := (convex_Icc (-r) r).mul_sub_le_image_sub_of_le_deriv
      hf hdiff hlower 0 hzero u hu hu0
    simpa only [phaseSlope, ite_eq_left hu0, sub_zero, hf0] using h
  · have h := (convex_Icc (-r) r).image_sub_le_mul_sub_of_deriv_le
      hf hdiff hupper u hu 0 hzero (le_of_not_ge hu0)
    simp only [phaseSlope, ite_eq_right hu0]
    rw [hf0] at h
    linarith

end

end BerryEsseen
