module

public import UniformTail.Multi258.Strip258Hull0
public import UniformTail.Multi258.Strip258Hull1
public import UniformTail.Multi258.Strip258Hull2
public import UniformTail.Multi258.Strip258Hull3

@[expose] public section
namespace Sharp.UniformTail.Multi258
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 4 → StripProblem index19
  | 0 => Strip258Hull0.problem
  | 1 => Strip258Hull1.problem
  | 2 => Strip258Hull2.problem
  | _ => Strip258Hull3.problem
theorem hulls_checked (j : Fin 4) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip258Hull0.hull_noisy
  · exact @Strip258Hull1.hull_noisy
  · exact @Strip258Hull2.hull_noisy
  · exact @Strip258Hull3.hull_noisy

end Sharp.UniformTail.Multi258
