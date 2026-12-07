module

public import UniformTail.Multi237.Strip237Hull0
public import UniformTail.Multi237.Strip237Hull1
public import UniformTail.Multi237.Strip237Hull2
public import UniformTail.Multi237.Strip237Hull3
public import UniformTail.Multi237.Strip237Hull4
public import UniformTail.Multi237.Strip237Hull5
public import UniformTail.Multi237.Strip237Exit0

@[expose] public section
namespace Sharp.UniformTail.Multi237
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 7 → StripProblem index19
  | 0 => Strip237Hull0.problem
  | 1 => Strip237Hull1.problem
  | 2 => Strip237Hull2.problem
  | 3 => Strip237Hull3.problem
  | 4 => Strip237Hull4.problem
  | 5 => Strip237Hull5.problem
  | _ => Strip237Exit0.problem
theorem hulls_checked (j : Fin 7) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip237Hull0.hull_noisy
  · exact @Strip237Hull1.hull_noisy
  · exact @Strip237Hull2.hull_noisy
  · exact @Strip237Hull3.hull_noisy
  · exact @Strip237Hull4.hull_noisy
  · exact @Strip237Hull5.hull_noisy
  · exact @Strip237Exit0.hull_noisy

end Sharp.UniformTail.Multi237
