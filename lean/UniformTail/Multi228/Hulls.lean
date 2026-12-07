module

public import UniformTail.Multi228.Strip228Hull0
public import UniformTail.Multi228.Strip228Hull1
public import UniformTail.Multi228.Strip228Hull2
public import UniformTail.Multi228.Strip228Hull3
public import UniformTail.Multi228.Strip228Hull4
public import UniformTail.Multi228.Strip228Hull5
public import UniformTail.Multi228.Strip228Hull6
public import UniformTail.Multi228.Strip228Hull7

@[expose] public section
namespace Sharp.UniformTail.Multi228
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 8 → StripProblem index19
  | 0 => Strip228Hull0.problem
  | 1 => Strip228Hull1.problem
  | 2 => Strip228Hull2.problem
  | 3 => Strip228Hull3.problem
  | 4 => Strip228Hull4.problem
  | 5 => Strip228Hull5.problem
  | 6 => Strip228Hull6.problem
  | _ => Strip228Hull7.problem
theorem hulls_checked (j : Fin 8) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip228Hull0.hull_noisy
  · exact @Strip228Hull1.hull_noisy
  · exact @Strip228Hull2.hull_noisy
  · exact @Strip228Hull3.hull_noisy
  · exact @Strip228Hull4.hull_noisy
  · exact @Strip228Hull5.hull_noisy
  · exact @Strip228Hull6.hull_noisy
  · exact @Strip228Hull7.hull_noisy

end Sharp.UniformTail.Multi228
