module
public import BaseThroughFourteen
public import ThroughEighteen

/-! Composition of the unconditional starting cases, four fixed-index
steps, and an arbitrary induction step starting at nineteen. -/

public section
namespace Sharp
open BerryEsseen

theorem upper_from_uniform_step
    (step : ∀ {n : ℕ}, 19 ≤ n → optimalConstant (n-1) ≤ esseenConstant →
      optimalConstant n ≤ esseenConstant) {n : ℕ} (hn : 1 ≤ n) :
    optimalConstant n ≤ esseenConstant := by
  have b14 := base_one_through_fourteen (n:=14) (by decide) (by decide)
  have b15 := Step15.fourteen_to_fifteen b14
  have b16 := Step16.fifteen_to_sixteen b15
  have b17 := Seventeen.sixteen_to_seventeen b16
  have b18 := Eighteen.seventeen_to_eighteen b17
  by_cases small : n ≤ 14
  · exact base_one_through_fourteen hn small
  by_cases high : 18 ≤ n
  · clear hn small
    induction n, high using Nat.le_induction with
    | base => exact b18
    | succ k hk ih => exact step (by omega) (by simpa using ih)
  have range : n=15 ∨ n=16 ∨ n=17 := by omega
  rcases range with rfl | rfl | rfl
  · exact b15
  · exact b16
  · exact b17

end Sharp
#print axioms Sharp.upper_from_uniform_step
