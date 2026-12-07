module

public import UniformTail.Multi239.Strip239Hull0
public import UniformTail.Multi239.Strip239Hull1
public import UniformTail.Multi239.Strip239Hull2
public import UniformTail.Multi239.Strip239Hull3
public import UniformTail.Multi239.Strip239Hull4
public import UniformTail.Multi239.Strip239Hull5
public import UniformTail.Multi239.Strip239Hull6

@[expose] public section
namespace Sharp.UniformTail.Multi239
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 7 → StripProblem index19
  | 0 => Strip239Hull0.problem
  | 1 => Strip239Hull1.problem
  | 2 => Strip239Hull2.problem
  | 3 => Strip239Hull3.problem
  | 4 => Strip239Hull4.problem
  | 5 => Strip239Hull5.problem
  | _ => Strip239Hull6.problem
theorem hulls_checked (j : Fin 7) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip239Hull0.hull_noisy
  · exact @Strip239Hull1.hull_noisy
  · exact @Strip239Hull2.hull_noisy
  · exact @Strip239Hull3.hull_noisy
  · exact @Strip239Hull4.hull_noisy
  · exact @Strip239Hull5.hull_noisy
  · exact @Strip239Hull6.hull_noisy

end Sharp.UniformTail.Multi239
