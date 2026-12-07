module

public import BerryEsseen.Probability.ThreeSummand

/-! The four-summand bound used by the five-summand reduction. -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace BerryEsseen

theorem optimalConstant_four_lt_4097_div_10000 : optimalConstant 4 < (4097/10000 : ℝ) :=
  lt_of_le_of_lt Sharp.SmallMoments.four_constant (by norm_num)

theorem optimalConstant_four_le_4097_div_10000 : optimalConstant 4 ≤ (4097/10000 : ℝ) :=
  optimalConstant_four_lt_4097_div_10000.le

theorem optimalConstant_four_lt_esseenConstant : optimalConstant 4 < esseenConstant :=
  optimalConstant_four_lt_4097_div_10000.trans certConstCE_lower

theorem fixedIndexUpperBound_four_esseenConstant : FixedIndexUpperBound 4 esseenConstant :=
  (fixedIndexUpperBound_iff_optimalConstant_le 4 (by decide) _).mpr optimalConstant_four_lt_esseenConstant.le

end BerryEsseen
