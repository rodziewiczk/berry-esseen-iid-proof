module

public import UniformTail.Multi207.Strip207Hull0
public import UniformTail.Multi207.Strip207Hull1
public import UniformTail.Multi207.Strip207Hull2
public import UniformTail.Multi207.Strip207Hull3
public import UniformTail.Multi207.Strip207Hull4
public import UniformTail.Multi207.Strip207Hull5

@[expose] public section
namespace Sharp.UniformTail.Multi207
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 6 → StripProblem index19
  | 0 => Strip207Hull0.problem
  | 1 => Strip207Hull1.problem
  | 2 => Strip207Hull2.problem
  | 3 => Strip207Hull3.problem
  | 4 => Strip207Hull4.problem
  | _ => Strip207Hull5.problem
theorem hulls_checked (j : Fin 6) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip207Hull0.hull_noisy
  · exact @Strip207Hull1.hull_noisy
  · exact @Strip207Hull2.hull_noisy
  · exact @Strip207Hull3.hull_noisy
  · exact @Strip207Hull4.hull_noisy
  · exact @Strip207Hull5.hull_noisy

end Sharp.UniformTail.Multi207
