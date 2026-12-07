module

public import BerryEsseen.Probability.SixToNineComplete
public import SmallMoments.E4.Steps
public import BerryEsseen.Assembly.Finite13
public import BerryEsseen.Assembly.Finite14

/-! Connect the unconditional starting cases to the new conditioning steps.
No result at a larger sample size is used to establish a smaller one. -/

public section
namespace Sharp
open BerryEsseen SmallMoments.Compact

theorem base_one_through_fourteen {n : ℕ} (lo : 1 ≤ n) (hi : n ≤ 14) :
    optimalConstant n ≤ esseenConstant := by
  obtain ⟨_,_,_,_,_,_,_,_,_,throughNine,_⟩ := starting_cases_n1_to_9
  by_cases first : n ≤ 9
  · exact throughNine n ⟨lo,first⟩
  have ten := nine_to_ten (throughNine 9 ⟨by decide, by decide⟩)
  have eleven := ten_to_eleven ten
  have twelve := eleven_to_twelve eleven
  have thirteen := optimalConstant_13_le_of_pred twelve
  have casesLeft : n=10 ∨ n=11 ∨ n=12 ∨ n=13 ∨ n=14 := by omega
  rcases casesLeft with rfl | rfl | rfl | rfl | rfl
  · exact ten
  · exact eleven
  · exact twelve
  · exact thirteen
  · exact optimalConstant_14_le_of_pred thirteen

end Sharp
