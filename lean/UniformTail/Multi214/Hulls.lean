module

public import UniformTail.Multi214.Strip214Hull0
public import UniformTail.Multi214.Strip214Hull1
public import UniformTail.Multi214.Strip214Hull2
public import UniformTail.Multi214.Strip214Hull3
public import UniformTail.Multi214.Strip214Hull4
public import UniformTail.Multi214.Strip214Hull5
public import UniformTail.Multi214.Strip214Hull6
public import UniformTail.Multi214.Strip214Hull7
public import UniformTail.Multi214.Strip214Hull8
public import UniformTail.Multi214.Strip214Hull9
public import UniformTail.Multi214.Strip214Hull10
public import UniformTail.Multi214.Strip214Hull11
public import UniformTail.Multi214.Strip214Hull12
public import UniformTail.Multi214.Strip214Hull13
public import UniformTail.Multi214.Strip214Exit0
public import UniformTail.Multi214.Strip214Exit1
public import UniformTail.Multi214.Strip214Exit2
public import UniformTail.Multi214.Strip214Exit3

@[expose] public section
namespace Sharp.UniformTail.Multi214
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 18 → StripProblem index19
  | 0 => Strip214Hull0.problem
  | 1 => Strip214Hull1.problem
  | 2 => Strip214Hull2.problem
  | 3 => Strip214Hull3.problem
  | 4 => Strip214Hull4.problem
  | 5 => Strip214Hull5.problem
  | 6 => Strip214Hull6.problem
  | 7 => Strip214Hull7.problem
  | 8 => Strip214Hull8.problem
  | 9 => Strip214Hull9.problem
  | 10 => Strip214Hull10.problem
  | 11 => Strip214Hull11.problem
  | 12 => Strip214Hull12.problem
  | 13 => Strip214Hull13.problem
  | 14 => Strip214Exit0.problem
  | 15 => Strip214Exit1.problem
  | 16 => Strip214Exit2.problem
  | _ => Strip214Exit3.problem
theorem hulls_checked (j : Fin 18) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip214Hull0.hull_noisy
  · exact @Strip214Hull1.hull_noisy
  · exact @Strip214Hull2.hull_noisy
  · exact @Strip214Hull3.hull_noisy
  · exact @Strip214Hull4.hull_noisy
  · exact @Strip214Hull5.hull_noisy
  · exact @Strip214Hull6.hull_noisy
  · exact @Strip214Hull7.hull_noisy
  · exact @Strip214Hull8.hull_noisy
  · exact @Strip214Hull9.hull_noisy
  · exact @Strip214Hull10.hull_noisy
  · exact @Strip214Hull11.hull_noisy
  · exact @Strip214Hull12.hull_noisy
  · exact @Strip214Hull13.hull_noisy
  · exact @Strip214Exit0.hull_noisy
  · exact @Strip214Exit1.hull_noisy
  · exact @Strip214Exit2.hull_noisy
  · exact @Strip214Exit3.hull_noisy

end Sharp.UniformTail.Multi214
