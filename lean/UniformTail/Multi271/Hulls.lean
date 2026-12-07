module

public import UniformTail.Multi271.Strip271Hull0
public import UniformTail.Multi271.Strip271Hull1
public import UniformTail.Multi271.Strip271Hull2

@[expose] public section
namespace Sharp.UniformTail.Multi271
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 3 → StripProblem index19
  | 0 => Strip271Hull0.problem
  | 1 => Strip271Hull1.problem
  | _ => Strip271Hull2.problem
theorem hulls_checked (j : Fin 3) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip271Hull0.hull_noisy
  · exact @Strip271Hull1.hull_noisy
  · exact @Strip271Hull2.hull_noisy

end Sharp.UniformTail.Multi271
