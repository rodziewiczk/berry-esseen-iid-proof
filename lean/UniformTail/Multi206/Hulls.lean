module

public import UniformTail.Multi206.Strip206Hull0
public import UniformTail.Multi206.Strip206Hull1
public import UniformTail.Multi206.Strip206Hull2
public import UniformTail.Multi206.Strip206Hull3
public import UniformTail.Multi206.Strip206Hull4

@[expose] public section
namespace Sharp.UniformTail.Multi206
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 5 → StripProblem index19
  | 0 => Strip206Hull0.problem
  | 1 => Strip206Hull1.problem
  | 2 => Strip206Hull2.problem
  | 3 => Strip206Hull3.problem
  | _ => Strip206Hull4.problem
theorem hulls_checked (j : Fin 5) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip206Hull0.hull_noisy
  · exact @Strip206Hull1.hull_noisy
  · exact @Strip206Hull2.hull_noisy
  · exact @Strip206Hull3.hull_noisy
  · exact @Strip206Hull4.hull_noisy

end Sharp.UniformTail.Multi206
