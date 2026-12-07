module

public import UniformTail.Multi231.Strip231Hull0
public import UniformTail.Multi231.Strip231Hull1
public import UniformTail.Multi231.Strip231Hull2
public import UniformTail.Multi231.Strip231Hull3
public import UniformTail.Multi231.Strip231Hull4
public import UniformTail.Multi231.Strip231Hull5
public import UniformTail.Multi231.Strip231Hull6

@[expose] public section
namespace Sharp.UniformTail.Multi231
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 7 → StripProblem index19
  | 0 => Strip231Hull0.problem
  | 1 => Strip231Hull1.problem
  | 2 => Strip231Hull2.problem
  | 3 => Strip231Hull3.problem
  | 4 => Strip231Hull4.problem
  | 5 => Strip231Hull5.problem
  | _ => Strip231Hull6.problem
theorem hulls_checked (j : Fin 7) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip231Hull0.hull_noisy
  · exact @Strip231Hull1.hull_noisy
  · exact @Strip231Hull2.hull_noisy
  · exact @Strip231Hull3.hull_noisy
  · exact @Strip231Hull4.hull_noisy
  · exact @Strip231Hull5.hull_noisy
  · exact @Strip231Hull6.hull_noisy

end Sharp.UniformTail.Multi231
