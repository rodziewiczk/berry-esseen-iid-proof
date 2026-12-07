module

public import UniformTail.Multi203.Strip203Hull0
public import UniformTail.Multi203.Strip203Hull1
public import UniformTail.Multi203.Strip203Hull2

@[expose] public section
namespace Sharp.UniformTail.Multi203
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 3 → StripProblem index19
  | 0 => Strip203Hull0.problem
  | 1 => Strip203Hull1.problem
  | _ => Strip203Hull2.problem
theorem hulls_checked (j : Fin 3) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip203Hull0.hull_noisy
  · exact @Strip203Hull1.hull_noisy
  · exact @Strip203Hull2.hull_noisy

end Sharp.UniformTail.Multi203
