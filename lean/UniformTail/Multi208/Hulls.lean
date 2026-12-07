module

public import UniformTail.Multi208.Strip208Hull0
public import UniformTail.Multi208.Strip208Hull1
public import UniformTail.Multi208.Strip208Hull2
public import UniformTail.Multi208.Strip208Hull3
public import UniformTail.Multi208.Strip208Hull4
public import UniformTail.Multi208.Strip208Hull5

@[expose] public section
namespace Sharp.UniformTail.Multi208
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 6 → StripProblem index19
  | 0 => Strip208Hull0.problem
  | 1 => Strip208Hull1.problem
  | 2 => Strip208Hull2.problem
  | 3 => Strip208Hull3.problem
  | 4 => Strip208Hull4.problem
  | _ => Strip208Hull5.problem
theorem hulls_checked (j : Fin 6) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip208Hull0.hull_noisy
  · exact @Strip208Hull1.hull_noisy
  · exact @Strip208Hull2.hull_noisy
  · exact @Strip208Hull3.hull_noisy
  · exact @Strip208Hull4.hull_noisy
  · exact @Strip208Hull5.hull_noisy

end Sharp.UniformTail.Multi208
