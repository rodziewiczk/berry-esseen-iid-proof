module

public import UniformTail.Multi274.Strip274Hull0
public import UniformTail.Multi274.Strip274Hull1
public import UniformTail.Multi274.Strip274Hull2

@[expose] public section
namespace Sharp.UniformTail.Multi274
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 3 → StripProblem index19
  | 0 => Strip274Hull0.problem
  | 1 => Strip274Hull1.problem
  | _ => Strip274Hull2.problem
theorem hulls_checked (j : Fin 3) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip274Hull0.hull_noisy
  · exact @Strip274Hull1.hull_noisy
  · exact @Strip274Hull2.hull_noisy

end Sharp.UniformTail.Multi274
