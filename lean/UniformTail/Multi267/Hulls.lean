module

public import UniformTail.Multi267.Strip267Hull0
public import UniformTail.Multi267.Strip267Hull1
public import UniformTail.Multi267.Strip267Hull2

@[expose] public section
namespace Sharp.UniformTail.Multi267
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 3 → StripProblem index19
  | 0 => Strip267Hull0.problem
  | 1 => Strip267Hull1.problem
  | _ => Strip267Hull2.problem
theorem hulls_checked (j : Fin 3) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip267Hull0.hull_noisy
  · exact @Strip267Hull1.hull_noisy
  · exact @Strip267Hull2.hull_noisy

end Sharp.UniformTail.Multi267
