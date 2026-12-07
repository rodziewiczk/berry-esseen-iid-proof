module

public import UniformTail.Multi236.Strip236Hull0
public import UniformTail.Multi236.Strip236Hull1
public import UniformTail.Multi236.Strip236Hull2
public import UniformTail.Multi236.Strip236Hull3
public import UniformTail.Multi236.Strip236Hull4
public import UniformTail.Multi236.Strip236Hull5
public import UniformTail.Multi236.Strip236Exit0

@[expose] public section
namespace Sharp.UniformTail.Multi236
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 7 → StripProblem index19
  | 0 => Strip236Hull0.problem
  | 1 => Strip236Hull1.problem
  | 2 => Strip236Hull2.problem
  | 3 => Strip236Hull3.problem
  | 4 => Strip236Hull4.problem
  | 5 => Strip236Hull5.problem
  | _ => Strip236Exit0.problem
theorem hulls_checked (j : Fin 7) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip236Hull0.hull_noisy
  · exact @Strip236Hull1.hull_noisy
  · exact @Strip236Hull2.hull_noisy
  · exact @Strip236Hull3.hull_noisy
  · exact @Strip236Hull4.hull_noisy
  · exact @Strip236Hull5.hull_noisy
  · exact @Strip236Exit0.hull_noisy

end Sharp.UniformTail.Multi236
