module

public import BerryEsseen.Probability.TwoSummand
public import BerryEsseen.Probability.FiniteSupportFourier

/-! The three-summand upper bound from the common conditioning proof. -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace BerryEsseen

/-- The signed third moment is dominated by the absolute third moment. -/
theorem StandardizedLaw.abs_thirdSignedMoment_le_thirdAbsoluteMoment
    {P : ProbabilityMeasure ℝ} (_hP : StandardizedLaw P) :
    |thirdSignedMoment P| ≤ thirdAbsoluteMoment P := by
  calc |thirdSignedMoment P| ≤ ∫ x : ℝ, |x^3| ∂(P:Measure ℝ) := abs_integral_le_integral_abs
       _ = thirdAbsoluteMoment P := by simp [thirdAbsoluteMoment,abs_pow]

theorem optimalConstant_three_le_finiteConstK3 : optimalConstant 3 ≤ finiteConstK3 :=
  Sharp.SmallMoments.three_constant

theorem optimalConstant_three_lt_esseenConstant : optimalConstant 3 < esseenConstant :=
  optimalConstant_three_le_finiteConstK3.trans_lt finiteConstK3_lt_esseenConstant

theorem fixedIndexUpperBound_three_esseenConstant : FixedIndexUpperBound 3 esseenConstant :=
  (fixedIndexUpperBound_iff_optimalConstant_le 3 (by decide) _).mpr optimalConstant_three_lt_esseenConstant.le

theorem StandardizedLaw.normalizedScore_three_le_finiteConstK3
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) : normalizedScore P 3 ≤ finiteConstK3 :=
  (normalizedScore_le_optimalConstant hP 3).trans optimalConstant_three_le_finiteConstK3

end BerryEsseen
