module

public import UniformTail.Multi235.Strip235Hull0
public import UniformTail.Multi235.Strip235Hull1
public import UniformTail.Multi235.Strip235Hull2
public import UniformTail.Multi235.Strip235Hull3
public import UniformTail.Multi235.Strip235Hull4
public import UniformTail.Multi235.Strip235Hull5
public import UniformTail.Multi235.Strip235Hull6

@[expose] public section
namespace Sharp.UniformTail.Multi235
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 7 → StripProblem index19
  | 0 => Strip235Hull0.problem
  | 1 => Strip235Hull1.problem
  | 2 => Strip235Hull2.problem
  | 3 => Strip235Hull3.problem
  | 4 => Strip235Hull4.problem
  | 5 => Strip235Hull5.problem
  | _ => Strip235Hull6.problem
theorem hulls_checked (j : Fin 7) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip235Hull0.hull_noisy
  · exact @Strip235Hull1.hull_noisy
  · exact @Strip235Hull2.hull_noisy
  · exact @Strip235Hull3.hull_noisy
  · exact @Strip235Hull4.hull_noisy
  · exact @Strip235Hull5.hull_noisy
  · exact @Strip235Hull6.hull_noisy

end Sharp.UniformTail.Multi235
