module

public import UniformTail.Multi246.Strip246Hull0
public import UniformTail.Multi246.Strip246Hull1
public import UniformTail.Multi246.Strip246Hull2
public import UniformTail.Multi246.Strip246Hull3
public import UniformTail.Multi246.Strip246Hull4
public import UniformTail.Multi246.Strip246Exit0

@[expose] public section
namespace Sharp.UniformTail.Multi246
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 6 → StripProblem index19
  | 0 => Strip246Hull0.problem
  | 1 => Strip246Hull1.problem
  | 2 => Strip246Hull2.problem
  | 3 => Strip246Hull3.problem
  | 4 => Strip246Hull4.problem
  | _ => Strip246Exit0.problem
theorem hulls_checked (j : Fin 6) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip246Hull0.hull_noisy
  · exact @Strip246Hull1.hull_noisy
  · exact @Strip246Hull2.hull_noisy
  · exact @Strip246Hull3.hull_noisy
  · exact @Strip246Hull4.hull_noisy
  · exact @Strip246Exit0.hull_noisy

end Sharp.UniformTail.Multi246
