module

public import UniformTail.Multi232.Strip232Hull0
public import UniformTail.Multi232.Strip232Hull1
public import UniformTail.Multi232.Strip232Hull2
public import UniformTail.Multi232.Strip232Hull3
public import UniformTail.Multi232.Strip232Hull4
public import UniformTail.Multi232.Strip232Hull5
public import UniformTail.Multi232.Strip232Hull6

@[expose] public section
namespace Sharp.UniformTail.Multi232
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 7 → StripProblem index19
  | 0 => Strip232Hull0.problem
  | 1 => Strip232Hull1.problem
  | 2 => Strip232Hull2.problem
  | 3 => Strip232Hull3.problem
  | 4 => Strip232Hull4.problem
  | 5 => Strip232Hull5.problem
  | _ => Strip232Hull6.problem
theorem hulls_checked (j : Fin 7) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip232Hull0.hull_noisy
  · exact @Strip232Hull1.hull_noisy
  · exact @Strip232Hull2.hull_noisy
  · exact @Strip232Hull3.hull_noisy
  · exact @Strip232Hull4.hull_noisy
  · exact @Strip232Hull5.hull_noisy
  · exact @Strip232Hull6.hull_noisy

end Sharp.UniformTail.Multi232
