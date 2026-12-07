module

public import UniformTail.Multi273.Strip273Hull0
public import UniformTail.Multi273.Strip273Hull1
public import UniformTail.Multi273.Strip273Hull2

@[expose] public section
namespace Sharp.UniformTail.Multi273
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 3 → StripProblem index19
  | 0 => Strip273Hull0.problem
  | 1 => Strip273Hull1.problem
  | _ => Strip273Hull2.problem
theorem hulls_checked (j : Fin 3) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip273Hull0.hull_noisy
  · exact @Strip273Hull1.hull_noisy
  · exact @Strip273Hull2.hull_noisy

end Sharp.UniformTail.Multi273
