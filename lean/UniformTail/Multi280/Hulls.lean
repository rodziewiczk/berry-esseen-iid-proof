module

public import UniformTail.Multi280.Strip280Hull0
public import UniformTail.Multi280.Strip280Hull1
public import UniformTail.Multi280.Strip280Hull2

@[expose] public section
namespace Sharp.UniformTail.Multi280
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 3 → StripProblem index19
  | 0 => Strip280Hull0.problem
  | 1 => Strip280Hull1.problem
  | _ => Strip280Hull2.problem
theorem hulls_checked (j : Fin 3) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip280Hull0.hull_noisy
  · exact @Strip280Hull1.hull_noisy
  · exact @Strip280Hull2.hull_noisy

end Sharp.UniformTail.Multi280
