module

public import UniformTail.Multi201.Strip201Hull0
public import UniformTail.Multi201.Strip201Hull1

@[expose] public section
namespace Sharp.UniformTail.Multi201
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 2 → StripProblem index19
  | 0 => Strip201Hull0.problem
  | _ => Strip201Hull1.problem
theorem hulls_checked (j : Fin 2) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip201Hull0.hull_noisy
  · exact @Strip201Hull1.hull_noisy

end Sharp.UniformTail.Multi201
