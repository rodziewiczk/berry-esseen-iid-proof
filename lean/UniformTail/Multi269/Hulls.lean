module

public import UniformTail.Multi269.Strip269Hull0
public import UniformTail.Multi269.Strip269Hull1
public import UniformTail.Multi269.Strip269Hull2

@[expose] public section
namespace Sharp.UniformTail.Multi269
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 3 → StripProblem index19
  | 0 => Strip269Hull0.problem
  | 1 => Strip269Hull1.problem
  | _ => Strip269Hull2.problem
theorem hulls_checked (j : Fin 3) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip269Hull0.hull_noisy
  · exact @Strip269Hull1.hull_noisy
  · exact @Strip269Hull2.hull_noisy

end Sharp.UniformTail.Multi269
