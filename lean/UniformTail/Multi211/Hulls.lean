module

public import UniformTail.Multi211.Strip211Hull0
public import UniformTail.Multi211.Strip211Hull1
public import UniformTail.Multi211.Strip211Hull2
public import UniformTail.Multi211.Strip211Hull3
public import UniformTail.Multi211.Strip211Hull4
public import UniformTail.Multi211.Strip211Hull5
public import UniformTail.Multi211.Strip211Hull6
public import UniformTail.Multi211.Strip211Hull7
public import UniformTail.Multi211.Strip211Hull8
public import UniformTail.Multi211.Strip211Hull9
public import UniformTail.Multi211.Strip211Hull10
public import UniformTail.Multi211.Strip211Exit0
public import UniformTail.Multi211.Strip211Exit1
public import UniformTail.Multi211.Strip211Exit2

@[expose] public section
namespace Sharp.UniformTail.Multi211
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 14 → StripProblem index19
  | 0 => Strip211Hull0.problem
  | 1 => Strip211Hull1.problem
  | 2 => Strip211Hull2.problem
  | 3 => Strip211Hull3.problem
  | 4 => Strip211Hull4.problem
  | 5 => Strip211Hull5.problem
  | 6 => Strip211Hull6.problem
  | 7 => Strip211Hull7.problem
  | 8 => Strip211Hull8.problem
  | 9 => Strip211Hull9.problem
  | 10 => Strip211Hull10.problem
  | 11 => Strip211Exit0.problem
  | 12 => Strip211Exit1.problem
  | _ => Strip211Exit2.problem
theorem hulls_checked (j : Fin 14) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip211Hull0.hull_noisy
  · exact @Strip211Hull1.hull_noisy
  · exact @Strip211Hull2.hull_noisy
  · exact @Strip211Hull3.hull_noisy
  · exact @Strip211Hull4.hull_noisy
  · exact @Strip211Hull5.hull_noisy
  · exact @Strip211Hull6.hull_noisy
  · exact @Strip211Hull7.hull_noisy
  · exact @Strip211Hull8.hull_noisy
  · exact @Strip211Hull9.hull_noisy
  · exact @Strip211Hull10.hull_noisy
  · exact @Strip211Exit0.hull_noisy
  · exact @Strip211Exit1.hull_noisy
  · exact @Strip211Exit2.hull_noisy

end Sharp.UniformTail.Multi211
