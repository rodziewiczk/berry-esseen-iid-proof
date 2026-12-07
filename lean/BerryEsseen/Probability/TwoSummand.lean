module

public import BerryEsseen.Certificates.FiniteBaseCerts
public import BerryEsseen.Probability.OneSummand
public import SmallMoments.TwoToFour

/-! The two-summand upper bound from the common conditioning proof. -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace BerryEsseen

theorem optimalConstant_two_le_finiteConstK2 : optimalConstant 2 ≤ finiteConstK2 :=
  Sharp.SmallMoments.two_constant

theorem optimalConstant_two_lt_esseenConstant : optimalConstant 2 < esseenConstant :=
  optimalConstant_two_le_finiteConstK2.trans_lt finiteConstK2_lt_esseenConstant

theorem fixedIndexUpperBound_two_esseenConstant : FixedIndexUpperBound 2 esseenConstant :=
  (fixedIndexUpperBound_iff_optimalConstant_le 2 (by decide) _).mpr optimalConstant_two_lt_esseenConstant.le

theorem StandardizedLaw.normalizedScore_two_le_finiteConstK2
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) : normalizedScore P 2 ≤ finiteConstK2 :=
  (normalizedScore_le_optimalConstant hP 2).trans optimalConstant_two_le_finiteConstK2

end BerryEsseen
