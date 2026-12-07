module

public import UniformTail.Multi212.Strip212Hull0
public import UniformTail.Multi212.Strip212Hull1
public import UniformTail.Multi212.Strip212Hull2
public import UniformTail.Multi212.Strip212Hull3
public import UniformTail.Multi212.Strip212Hull4
public import UniformTail.Multi212.Strip212Hull5
public import UniformTail.Multi212.Strip212Hull6
public import UniformTail.Multi212.Strip212Hull7
public import UniformTail.Multi212.Strip212Hull8
public import UniformTail.Multi212.Strip212Hull9
public import UniformTail.Multi212.Strip212Hull10
public import UniformTail.Multi212.Strip212Exit0
public import UniformTail.Multi212.Strip212Exit1
public import UniformTail.Multi212.Strip212Exit2

@[expose] public section
namespace Sharp.UniformTail.Multi212
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 14 → StripProblem index19
  | 0 => Strip212Hull0.problem
  | 1 => Strip212Hull1.problem
  | 2 => Strip212Hull2.problem
  | 3 => Strip212Hull3.problem
  | 4 => Strip212Hull4.problem
  | 5 => Strip212Hull5.problem
  | 6 => Strip212Hull6.problem
  | 7 => Strip212Hull7.problem
  | 8 => Strip212Hull8.problem
  | 9 => Strip212Hull9.problem
  | 10 => Strip212Hull10.problem
  | 11 => Strip212Exit0.problem
  | 12 => Strip212Exit1.problem
  | _ => Strip212Exit2.problem
theorem hulls_checked (j : Fin 14) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip212Hull0.hull_noisy
  · exact @Strip212Hull1.hull_noisy
  · exact @Strip212Hull2.hull_noisy
  · exact @Strip212Hull3.hull_noisy
  · exact @Strip212Hull4.hull_noisy
  · exact @Strip212Hull5.hull_noisy
  · exact @Strip212Hull6.hull_noisy
  · exact @Strip212Hull7.hull_noisy
  · exact @Strip212Hull8.hull_noisy
  · exact @Strip212Hull9.hull_noisy
  · exact @Strip212Hull10.hull_noisy
  · exact @Strip212Exit0.hull_noisy
  · exact @Strip212Exit1.hull_noisy
  · exact @Strip212Exit2.hull_noisy

end Sharp.UniformTail.Multi212
