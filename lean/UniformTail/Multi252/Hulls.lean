module

public import UniformTail.Multi252.Strip252Hull0
public import UniformTail.Multi252.Strip252Hull1
public import UniformTail.Multi252.Strip252Hull2
public import UniformTail.Multi252.Strip252Hull3

@[expose] public section
namespace Sharp.UniformTail.Multi252
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 4 → StripProblem index19
  | 0 => Strip252Hull0.problem
  | 1 => Strip252Hull1.problem
  | 2 => Strip252Hull2.problem
  | _ => Strip252Hull3.problem
theorem hulls_checked (j : Fin 4) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip252Hull0.hull_noisy
  · exact @Strip252Hull1.hull_noisy
  · exact @Strip252Hull2.hull_noisy
  · exact @Strip252Hull3.hull_noisy

end Sharp.UniformTail.Multi252
