module

public import UniformTail.Multi272.Strip272Hull0
public import UniformTail.Multi272.Strip272Hull1
public import UniformTail.Multi272.Strip272Hull2

@[expose] public section
namespace Sharp.UniformTail.Multi272
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 3 → StripProblem index19
  | 0 => Strip272Hull0.problem
  | 1 => Strip272Hull1.problem
  | _ => Strip272Hull2.problem
theorem hulls_checked (j : Fin 3) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip272Hull0.hull_noisy
  · exact @Strip272Hull1.hull_noisy
  · exact @Strip272Hull2.hull_noisy

end Sharp.UniformTail.Multi272
