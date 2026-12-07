module

public import UniformTail.Multi257.Strip257Hull0
public import UniformTail.Multi257.Strip257Hull1
public import UniformTail.Multi257.Strip257Hull2
public import UniformTail.Multi257.Strip257Hull3

@[expose] public section
namespace Sharp.UniformTail.Multi257
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 4 → StripProblem index19
  | 0 => Strip257Hull0.problem
  | 1 => Strip257Hull1.problem
  | 2 => Strip257Hull2.problem
  | _ => Strip257Hull3.problem
theorem hulls_checked (j : Fin 4) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip257Hull0.hull_noisy
  · exact @Strip257Hull1.hull_noisy
  · exact @Strip257Hull2.hull_noisy
  · exact @Strip257Hull3.hull_noisy

end Sharp.UniformTail.Multi257
