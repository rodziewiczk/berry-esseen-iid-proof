module

public import UniformTail.Multi233.Strip233Hull0
public import UniformTail.Multi233.Strip233Hull1
public import UniformTail.Multi233.Strip233Hull2
public import UniformTail.Multi233.Strip233Hull3
public import UniformTail.Multi233.Strip233Hull4
public import UniformTail.Multi233.Strip233Hull5
public import UniformTail.Multi233.Strip233Hull6

@[expose] public section
namespace Sharp.UniformTail.Multi233
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 7 → StripProblem index19
  | 0 => Strip233Hull0.problem
  | 1 => Strip233Hull1.problem
  | 2 => Strip233Hull2.problem
  | 3 => Strip233Hull3.problem
  | 4 => Strip233Hull4.problem
  | 5 => Strip233Hull5.problem
  | _ => Strip233Hull6.problem
theorem hulls_checked (j : Fin 7) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip233Hull0.hull_noisy
  · exact @Strip233Hull1.hull_noisy
  · exact @Strip233Hull2.hull_noisy
  · exact @Strip233Hull3.hull_noisy
  · exact @Strip233Hull4.hull_noisy
  · exact @Strip233Hull5.hull_noisy
  · exact @Strip233Hull6.hull_noisy

end Sharp.UniformTail.Multi233
