module

public import BerryEsseen.Assembly.Induction
public import BerryEsseen.Targets

/-!
# Connecting the induction to the manuscript's actual target propositions

This theorem instantiates the elementary induction with the optimal constants
defined from actual iid laws. The finite base and weak analytic propagation
claim are explicit assumptions, not proved providers. Optimality of the sharp
constant and convergence of the optimal constants remain separate obligations.
-/

public section

noncomputable section

namespace BerryEsseen

/-- The finite base and weak propagation of Proposition `j:local:weak-extension`
yield the actual all-law CDF upper target. The conversion uses the proved
equivalence with the fixed-index supremum, including its nonemptiness and
boundedness. -/
theorem sharpUpperBound_of_base_and_weak_step
    (base : ∀ n, 1 ≤ n → n ≤ 42 → optimalConstant n ≤ esseenConstant)
    (weakStep : ∀ n, 43 ≤ n →
      optimalConstant (n - 1) ≤ esseenConstant →
      optimalConstant (n - 2) ≤ esseenConstant →
      optimalConstant n ≤ esseenConstant) :
    SharpUpperBound := by
  have upper := upper_of_base_and_weak_step optimalConstant esseenConstant base weakStep
  intro n hn
  exact (fixedIndexUpperBound_iff_optimalConstant_le n hn esseenConstant).mpr
    (upper n (by omega))

end BerryEsseen
