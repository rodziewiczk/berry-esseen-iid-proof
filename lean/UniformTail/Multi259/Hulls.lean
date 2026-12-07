module

public import UniformTail.Multi259.Strip259Hull0
public import UniformTail.Multi259.Strip259Hull1
public import UniformTail.Multi259.Strip259Hull2
public import UniformTail.Multi259.Strip259Hull3

@[expose] public section
namespace Sharp.UniformTail.Multi259
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 4 → StripProblem index19
  | 0 => Strip259Hull0.problem
  | 1 => Strip259Hull1.problem
  | 2 => Strip259Hull2.problem
  | _ => Strip259Hull3.problem
theorem hulls_checked (j : Fin 4) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip259Hull0.hull_noisy
  · exact @Strip259Hull1.hull_noisy
  · exact @Strip259Hull2.hull_noisy
  · exact @Strip259Hull3.hull_noisy

end Sharp.UniformTail.Multi259
