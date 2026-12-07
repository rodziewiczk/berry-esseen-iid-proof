module

public import UniformTail.StationaryCounterexample
public import UniformTail.Windows.Bridge
public import UniformTail.Joined.Range191To407

/-! Any first violation in the tail has the score of a stationary
interior jump of a standardized Bernoulli sum. The two tables identify
every possible set of moments with its checked probability strips. -/

@[expose] public section
open Real MeasureTheory Set BerryEsseen Sharp.FixedIndex
namespace Sharp.UniformTail

theorem stationary_jump_of_first_violation {n : ℕ} (hn : 19 ≤ n)
    (previous : optimalConstant (n-1) ≤ esseenConstant) (bad : esseenConstant < optimalConstant n) :
    ∃ (p : ℝ) (k : ℕ), p ∈ Ioo (0:ℝ) 1 ∧ 0 < k ∧ k < n ∧
      binaryRightScore p n k = optimalConstant n ∧
      binaryParameterSlope n k (k+1) 1 (optimalConstant n) p = 0 :=
  stationary_counterexample RootBands.catalog Windows.catalog_rows
    Joined.Range191To407.checked hn previous bad

end Sharp.UniformTail
#print axioms Sharp.UniformTail.stationary_jump_of_first_violation
