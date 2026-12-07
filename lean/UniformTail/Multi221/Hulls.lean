module

public import UniformTail.Multi221.Strip221Hull0
public import UniformTail.Multi221.Strip221Hull1
public import UniformTail.Multi221.Strip221Hull2
public import UniformTail.Multi221.Strip221Hull3
public import UniformTail.Multi221.Strip221Hull4
public import UniformTail.Multi221.Strip221Hull5
public import UniformTail.Multi221.Strip221Hull6
public import UniformTail.Multi221.Strip221Hull7
public import UniformTail.Multi221.Strip221Hull8
public import UniformTail.Multi221.Strip221Exit0

@[expose] public section
namespace Sharp.UniformTail.Multi221
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 10 → StripProblem index19
  | 0 => Strip221Hull0.problem
  | 1 => Strip221Hull1.problem
  | 2 => Strip221Hull2.problem
  | 3 => Strip221Hull3.problem
  | 4 => Strip221Hull4.problem
  | 5 => Strip221Hull5.problem
  | 6 => Strip221Hull6.problem
  | 7 => Strip221Hull7.problem
  | 8 => Strip221Hull8.problem
  | _ => Strip221Exit0.problem
theorem hulls_checked (j : Fin 10) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip221Hull0.hull_noisy
  · exact @Strip221Hull1.hull_noisy
  · exact @Strip221Hull2.hull_noisy
  · exact @Strip221Hull3.hull_noisy
  · exact @Strip221Hull4.hull_noisy
  · exact @Strip221Hull5.hull_noisy
  · exact @Strip221Hull6.hull_noisy
  · exact @Strip221Hull7.hull_noisy
  · exact @Strip221Hull8.hull_noisy
  · exact @Strip221Exit0.hull_noisy

end Sharp.UniformTail.Multi221
