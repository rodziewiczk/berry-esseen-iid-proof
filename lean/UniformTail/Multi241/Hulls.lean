module

public import UniformTail.Multi241.Strip241Hull0
public import UniformTail.Multi241.Strip241Hull1
public import UniformTail.Multi241.Strip241Hull2
public import UniformTail.Multi241.Strip241Hull3
public import UniformTail.Multi241.Strip241Hull4
public import UniformTail.Multi241.Strip241Hull5
public import UniformTail.Multi241.Strip241Hull6

@[expose] public section
namespace Sharp.UniformTail.Multi241
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 7 → StripProblem index19
  | 0 => Strip241Hull0.problem
  | 1 => Strip241Hull1.problem
  | 2 => Strip241Hull2.problem
  | 3 => Strip241Hull3.problem
  | 4 => Strip241Hull4.problem
  | 5 => Strip241Hull5.problem
  | _ => Strip241Hull6.problem
theorem hulls_checked (j : Fin 7) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip241Hull0.hull_noisy
  · exact @Strip241Hull1.hull_noisy
  · exact @Strip241Hull2.hull_noisy
  · exact @Strip241Hull3.hull_noisy
  · exact @Strip241Hull4.hull_noisy
  · exact @Strip241Hull5.hull_noisy
  · exact @Strip241Hull6.hull_noisy

end Sharp.UniformTail.Multi241
