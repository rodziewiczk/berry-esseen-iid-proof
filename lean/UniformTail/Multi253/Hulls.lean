module

public import UniformTail.Multi253.Strip253Hull0
public import UniformTail.Multi253.Strip253Hull1
public import UniformTail.Multi253.Strip253Hull2
public import UniformTail.Multi253.Strip253Hull3

@[expose] public section
namespace Sharp.UniformTail.Multi253
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 4 → StripProblem index19
  | 0 => Strip253Hull0.problem
  | 1 => Strip253Hull1.problem
  | 2 => Strip253Hull2.problem
  | _ => Strip253Hull3.problem
theorem hulls_checked (j : Fin 4) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip253Hull0.hull_noisy
  · exact @Strip253Hull1.hull_noisy
  · exact @Strip253Hull2.hull_noisy
  · exact @Strip253Hull3.hull_noisy

end Sharp.UniformTail.Multi253
