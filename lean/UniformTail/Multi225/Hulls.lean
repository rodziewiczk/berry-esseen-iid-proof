module

public import UniformTail.Multi225.Strip225Hull0
public import UniformTail.Multi225.Strip225Hull1
public import UniformTail.Multi225.Strip225Hull2
public import UniformTail.Multi225.Strip225Hull3
public import UniformTail.Multi225.Strip225Hull4
public import UniformTail.Multi225.Strip225Hull5

@[expose] public section
namespace Sharp.UniformTail.Multi225
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 6 → StripProblem index19
  | 0 => Strip225Hull0.problem
  | 1 => Strip225Hull1.problem
  | 2 => Strip225Hull2.problem
  | 3 => Strip225Hull3.problem
  | 4 => Strip225Hull4.problem
  | _ => Strip225Hull5.problem
theorem hulls_checked (j : Fin 6) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip225Hull0.hull_noisy
  · exact @Strip225Hull1.hull_noisy
  · exact @Strip225Hull2.hull_noisy
  · exact @Strip225Hull3.hull_noisy
  · exact @Strip225Hull4.hull_noisy
  · exact @Strip225Hull5.hull_noisy

end Sharp.UniformTail.Multi225
