module

public import UniformTail.Multi209.Strip209Hull0
public import UniformTail.Multi209.Strip209Hull1
public import UniformTail.Multi209.Strip209Hull2
public import UniformTail.Multi209.Strip209Hull3
public import UniformTail.Multi209.Strip209Hull4
public import UniformTail.Multi209.Strip209Hull5
public import UniformTail.Multi209.Strip209Hull6
public import UniformTail.Multi209.Strip209Hull7
public import UniformTail.Multi209.Strip209Hull8

@[expose] public section
namespace Sharp.UniformTail.Multi209
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 9 → StripProblem index19
  | 0 => Strip209Hull0.problem
  | 1 => Strip209Hull1.problem
  | 2 => Strip209Hull2.problem
  | 3 => Strip209Hull3.problem
  | 4 => Strip209Hull4.problem
  | 5 => Strip209Hull5.problem
  | 6 => Strip209Hull6.problem
  | 7 => Strip209Hull7.problem
  | _ => Strip209Hull8.problem
theorem hulls_checked (j : Fin 9) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip209Hull0.hull_noisy
  · exact @Strip209Hull1.hull_noisy
  · exact @Strip209Hull2.hull_noisy
  · exact @Strip209Hull3.hull_noisy
  · exact @Strip209Hull4.hull_noisy
  · exact @Strip209Hull5.hull_noisy
  · exact @Strip209Hull6.hull_noisy
  · exact @Strip209Hull7.hull_noisy
  · exact @Strip209Hull8.hull_noisy

end Sharp.UniformTail.Multi209
