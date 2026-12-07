module

public import BerryEsseen.Probability.FourSummand
public import SmallMoments.Five.Complete

/-! The fifth step follows by conditioning on each draw. -/

@[expose] public section
noncomputable section
namespace BerryEsseen

theorem optimalConstant_five_le_esseenConstant : optimalConstant 5 ≤ esseenConstant :=
  (Sharp.SmallMoments.Five.five_constant.trans certConstCE_lower).le

theorem fixedIndexUpperBound_five_esseenConstant : FixedIndexUpperBound 5 esseenConstant :=
  (fixedIndexUpperBound_iff_optimalConstant_le 5 (by decide) _).mpr optimalConstant_five_le_esseenConstant

end BerryEsseen
