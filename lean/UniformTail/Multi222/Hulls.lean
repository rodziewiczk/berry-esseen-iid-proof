module

public import UniformTail.Multi222.Strip222Hull0
public import UniformTail.Multi222.Strip222Hull1
public import UniformTail.Multi222.Strip222Hull2
public import UniformTail.Multi222.Strip222Hull3
public import UniformTail.Multi222.Strip222Hull4
public import UniformTail.Multi222.Strip222Hull5
public import UniformTail.Multi222.Strip222Hull6
public import UniformTail.Multi222.Strip222Hull7

@[expose] public section
namespace Sharp.UniformTail.Multi222
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 8 → StripProblem index19
  | 0 => Strip222Hull0.problem
  | 1 => Strip222Hull1.problem
  | 2 => Strip222Hull2.problem
  | 3 => Strip222Hull3.problem
  | 4 => Strip222Hull4.problem
  | 5 => Strip222Hull5.problem
  | 6 => Strip222Hull6.problem
  | _ => Strip222Hull7.problem
theorem hulls_checked (j : Fin 8) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip222Hull0.hull_noisy
  · exact @Strip222Hull1.hull_noisy
  · exact @Strip222Hull2.hull_noisy
  · exact @Strip222Hull3.hull_noisy
  · exact @Strip222Hull4.hull_noisy
  · exact @Strip222Hull5.hull_noisy
  · exact @Strip222Hull6.hull_noisy
  · exact @Strip222Hull7.hull_noisy

end Sharp.UniformTail.Multi222
