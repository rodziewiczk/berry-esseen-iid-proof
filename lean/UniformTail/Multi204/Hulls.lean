module

public import UniformTail.Multi204.Strip204Hull0
public import UniformTail.Multi204.Strip204Hull1
public import UniformTail.Multi204.Strip204Hull2

@[expose] public section
namespace Sharp.UniformTail.Multi204
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 3 → StripProblem index19
  | 0 => Strip204Hull0.problem
  | 1 => Strip204Hull1.problem
  | _ => Strip204Hull2.problem
theorem hulls_checked (j : Fin 3) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip204Hull0.hull_noisy
  · exact @Strip204Hull1.hull_noisy
  · exact @Strip204Hull2.hull_noisy

end Sharp.UniformTail.Multi204
