module

public import UniformTail.Multi227.Strip227Hull0
public import UniformTail.Multi227.Strip227Hull1
public import UniformTail.Multi227.Strip227Hull2
public import UniformTail.Multi227.Strip227Hull3
public import UniformTail.Multi227.Strip227Hull4
public import UniformTail.Multi227.Strip227Hull5
public import UniformTail.Multi227.Strip227Hull6
public import UniformTail.Multi227.Strip227Hull7

@[expose] public section
namespace Sharp.UniformTail.Multi227
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 8 → StripProblem index19
  | 0 => Strip227Hull0.problem
  | 1 => Strip227Hull1.problem
  | 2 => Strip227Hull2.problem
  | 3 => Strip227Hull3.problem
  | 4 => Strip227Hull4.problem
  | 5 => Strip227Hull5.problem
  | 6 => Strip227Hull6.problem
  | _ => Strip227Hull7.problem
theorem hulls_checked (j : Fin 8) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip227Hull0.hull_noisy
  · exact @Strip227Hull1.hull_noisy
  · exact @Strip227Hull2.hull_noisy
  · exact @Strip227Hull3.hull_noisy
  · exact @Strip227Hull4.hull_noisy
  · exact @Strip227Hull5.hull_noisy
  · exact @Strip227Hull6.hull_noisy
  · exact @Strip227Hull7.hull_noisy

end Sharp.UniformTail.Multi227
