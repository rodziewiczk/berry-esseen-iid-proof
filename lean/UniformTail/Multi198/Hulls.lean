module

public import UniformTail.Multi198.Strip198Hull0
public import UniformTail.Multi198.Strip198Hull1

@[expose] public section
namespace Sharp.UniformTail.Multi198
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 2 → StripProblem index19
  | 0 => Strip198Hull0.problem
  | _ => Strip198Hull1.problem
theorem hulls_checked (j : Fin 2) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip198Hull0.hull_noisy
  · exact @Strip198Hull1.hull_noisy

end Sharp.UniformTail.Multi198
