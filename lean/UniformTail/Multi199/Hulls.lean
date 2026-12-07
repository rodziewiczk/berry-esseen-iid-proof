module

public import UniformTail.Multi199.Strip199Hull0
public import UniformTail.Multi199.Strip199Hull1

@[expose] public section
namespace Sharp.UniformTail.Multi199
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 2 → StripProblem index19
  | 0 => Strip199Hull0.problem
  | _ => Strip199Hull1.problem
theorem hulls_checked (j : Fin 2) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip199Hull0.hull_noisy
  · exact @Strip199Hull1.hull_noisy

end Sharp.UniformTail.Multi199
