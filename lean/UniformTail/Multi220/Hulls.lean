module

public import UniformTail.Multi220.Strip220Hull0
public import UniformTail.Multi220.Strip220Hull1
public import UniformTail.Multi220.Strip220Hull2
public import UniformTail.Multi220.Strip220Hull3
public import UniformTail.Multi220.Strip220Hull4
public import UniformTail.Multi220.Strip220Hull5
public import UniformTail.Multi220.Strip220Hull6
public import UniformTail.Multi220.Strip220Hull7
public import UniformTail.Multi220.Strip220Hull8
public import UniformTail.Multi220.Strip220Hull9
public import UniformTail.Multi220.Strip220Exit0
public import UniformTail.Multi220.Strip220Exit1

@[expose] public section
namespace Sharp.UniformTail.Multi220
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 12 → StripProblem index19
  | 0 => Strip220Hull0.problem
  | 1 => Strip220Hull1.problem
  | 2 => Strip220Hull2.problem
  | 3 => Strip220Hull3.problem
  | 4 => Strip220Hull4.problem
  | 5 => Strip220Hull5.problem
  | 6 => Strip220Hull6.problem
  | 7 => Strip220Hull7.problem
  | 8 => Strip220Hull8.problem
  | 9 => Strip220Hull9.problem
  | 10 => Strip220Exit0.problem
  | _ => Strip220Exit1.problem
theorem hulls_checked (j : Fin 12) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip220Hull0.hull_noisy
  · exact @Strip220Hull1.hull_noisy
  · exact @Strip220Hull2.hull_noisy
  · exact @Strip220Hull3.hull_noisy
  · exact @Strip220Hull4.hull_noisy
  · exact @Strip220Hull5.hull_noisy
  · exact @Strip220Hull6.hull_noisy
  · exact @Strip220Hull7.hull_noisy
  · exact @Strip220Hull8.hull_noisy
  · exact @Strip220Hull9.hull_noisy
  · exact @Strip220Exit0.hull_noisy
  · exact @Strip220Exit1.hull_noisy

end Sharp.UniformTail.Multi220
