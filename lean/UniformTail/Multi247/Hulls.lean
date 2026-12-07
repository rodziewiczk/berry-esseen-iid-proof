module

public import UniformTail.Multi247.Strip247Hull0
public import UniformTail.Multi247.Strip247Hull1
public import UniformTail.Multi247.Strip247Hull2
public import UniformTail.Multi247.Strip247Hull3
public import UniformTail.Multi247.Strip247Hull4
public import UniformTail.Multi247.Strip247Exit0

@[expose] public section
namespace Sharp.UniformTail.Multi247
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 6 → StripProblem index19
  | 0 => Strip247Hull0.problem
  | 1 => Strip247Hull1.problem
  | 2 => Strip247Hull2.problem
  | 3 => Strip247Hull3.problem
  | 4 => Strip247Hull4.problem
  | _ => Strip247Exit0.problem
theorem hulls_checked (j : Fin 6) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip247Hull0.hull_noisy
  · exact @Strip247Hull1.hull_noisy
  · exact @Strip247Hull2.hull_noisy
  · exact @Strip247Hull3.hull_noisy
  · exact @Strip247Hull4.hull_noisy
  · exact @Strip247Exit0.hull_noisy

end Sharp.UniformTail.Multi247
