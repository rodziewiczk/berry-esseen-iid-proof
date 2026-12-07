module

public import UniformTail.Multi202.Strip202Hull0
public import UniformTail.Multi202.Strip202Hull1
public import UniformTail.Multi202.Strip202Hull2

@[expose] public section
namespace Sharp.UniformTail.Multi202
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 3 → StripProblem index19
  | 0 => Strip202Hull0.problem
  | 1 => Strip202Hull1.problem
  | _ => Strip202Hull2.problem
theorem hulls_checked (j : Fin 3) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip202Hull0.hull_noisy
  · exact @Strip202Hull1.hull_noisy
  · exact @Strip202Hull2.hull_noisy

end Sharp.UniformTail.Multi202
