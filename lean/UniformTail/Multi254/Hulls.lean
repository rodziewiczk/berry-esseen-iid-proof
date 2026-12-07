module

public import UniformTail.Multi254.Strip254Hull0
public import UniformTail.Multi254.Strip254Hull1
public import UniformTail.Multi254.Strip254Hull2
public import UniformTail.Multi254.Strip254Exit0

@[expose] public section
namespace Sharp.UniformTail.Multi254
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 4 → StripProblem index19
  | 0 => Strip254Hull0.problem
  | 1 => Strip254Hull1.problem
  | 2 => Strip254Hull2.problem
  | _ => Strip254Exit0.problem
theorem hulls_checked (j : Fin 4) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip254Hull0.hull_noisy
  · exact @Strip254Hull1.hull_noisy
  · exact @Strip254Hull2.hull_noisy
  · exact @Strip254Exit0.hull_noisy

end Sharp.UniformTail.Multi254
