module

public import UniformTail.Multi251.Strip251Hull0
public import UniformTail.Multi251.Strip251Hull1
public import UniformTail.Multi251.Strip251Hull2
public import UniformTail.Multi251.Strip251Hull3

@[expose] public section
namespace Sharp.UniformTail.Multi251
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 4 → StripProblem index19
  | 0 => Strip251Hull0.problem
  | 1 => Strip251Hull1.problem
  | 2 => Strip251Hull2.problem
  | _ => Strip251Hull3.problem
theorem hulls_checked (j : Fin 4) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip251Hull0.hull_noisy
  · exact @Strip251Hull1.hull_noisy
  · exact @Strip251Hull2.hull_noisy
  · exact @Strip251Hull3.hull_noisy

end Sharp.UniformTail.Multi251
