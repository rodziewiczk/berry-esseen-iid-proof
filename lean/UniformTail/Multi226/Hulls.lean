module

public import UniformTail.Multi226.Strip226Hull0
public import UniformTail.Multi226.Strip226Hull1
public import UniformTail.Multi226.Strip226Hull2
public import UniformTail.Multi226.Strip226Hull3
public import UniformTail.Multi226.Strip226Hull4
public import UniformTail.Multi226.Strip226Hull5
public import UniformTail.Multi226.Strip226Hull6
public import UniformTail.Multi226.Strip226Hull7

@[expose] public section
namespace Sharp.UniformTail.Multi226
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 8 → StripProblem index19
  | 0 => Strip226Hull0.problem
  | 1 => Strip226Hull1.problem
  | 2 => Strip226Hull2.problem
  | 3 => Strip226Hull3.problem
  | 4 => Strip226Hull4.problem
  | 5 => Strip226Hull5.problem
  | 6 => Strip226Hull6.problem
  | _ => Strip226Hull7.problem
theorem hulls_checked (j : Fin 8) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip226Hull0.hull_noisy
  · exact @Strip226Hull1.hull_noisy
  · exact @Strip226Hull2.hull_noisy
  · exact @Strip226Hull3.hull_noisy
  · exact @Strip226Hull4.hull_noisy
  · exact @Strip226Hull5.hull_noisy
  · exact @Strip226Hull6.hull_noisy
  · exact @Strip226Hull7.hull_noisy

end Sharp.UniformTail.Multi226
