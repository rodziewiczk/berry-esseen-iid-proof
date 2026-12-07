module

public import UniformTail.Multi230.Strip230Hull0
public import UniformTail.Multi230.Strip230Hull1
public import UniformTail.Multi230.Strip230Hull2
public import UniformTail.Multi230.Strip230Hull3
public import UniformTail.Multi230.Strip230Hull4
public import UniformTail.Multi230.Strip230Hull5
public import UniformTail.Multi230.Strip230Hull6

@[expose] public section
namespace Sharp.UniformTail.Multi230
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 7 → StripProblem index19
  | 0 => Strip230Hull0.problem
  | 1 => Strip230Hull1.problem
  | 2 => Strip230Hull2.problem
  | 3 => Strip230Hull3.problem
  | 4 => Strip230Hull4.problem
  | 5 => Strip230Hull5.problem
  | _ => Strip230Hull6.problem
theorem hulls_checked (j : Fin 7) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip230Hull0.hull_noisy
  · exact @Strip230Hull1.hull_noisy
  · exact @Strip230Hull2.hull_noisy
  · exact @Strip230Hull3.hull_noisy
  · exact @Strip230Hull4.hull_noisy
  · exact @Strip230Hull5.hull_noisy
  · exact @Strip230Hull6.hull_noisy

end Sharp.UniformTail.Multi230
