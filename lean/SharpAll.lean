module
public import SharpChain
public import UniformTail.StepFromNineteen

public section
namespace Sharp
open BerryEsseen

theorem sharp_upper_all_indices {n : ℕ} (hn : 1 ≤ n) : optimalConstant n ≤ esseenConstant :=
  upper_from_uniform_step UniformTail.step_from_nineteen hn

end Sharp
#print axioms Sharp.sharp_upper_all_indices
