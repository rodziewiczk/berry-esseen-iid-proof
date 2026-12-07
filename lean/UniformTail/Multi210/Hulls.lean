module

public import UniformTail.Multi210.Strip210Hull0
public import UniformTail.Multi210.Strip210Hull1
public import UniformTail.Multi210.Strip210Hull2
public import UniformTail.Multi210.Strip210Hull3
public import UniformTail.Multi210.Strip210Hull4
public import UniformTail.Multi210.Strip210Hull5
public import UniformTail.Multi210.Strip210Hull6
public import UniformTail.Multi210.Strip210Hull7
public import UniformTail.Multi210.Strip210Hull8
public import UniformTail.Multi210.Strip210Hull9
public import UniformTail.Multi210.Strip210Exit0

@[expose] public section
namespace Sharp.UniformTail.Multi210
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 11 → StripProblem index19
  | 0 => Strip210Hull0.problem
  | 1 => Strip210Hull1.problem
  | 2 => Strip210Hull2.problem
  | 3 => Strip210Hull3.problem
  | 4 => Strip210Hull4.problem
  | 5 => Strip210Hull5.problem
  | 6 => Strip210Hull6.problem
  | 7 => Strip210Hull7.problem
  | 8 => Strip210Hull8.problem
  | 9 => Strip210Hull9.problem
  | _ => Strip210Exit0.problem
theorem hulls_checked (j : Fin 11) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip210Hull0.hull_noisy
  · exact @Strip210Hull1.hull_noisy
  · exact @Strip210Hull2.hull_noisy
  · exact @Strip210Hull3.hull_noisy
  · exact @Strip210Hull4.hull_noisy
  · exact @Strip210Hull5.hull_noisy
  · exact @Strip210Hull6.hull_noisy
  · exact @Strip210Hull7.hull_noisy
  · exact @Strip210Hull8.hull_noisy
  · exact @Strip210Hull9.hull_noisy
  · exact @Strip210Exit0.hull_noisy

end Sharp.UniformTail.Multi210
