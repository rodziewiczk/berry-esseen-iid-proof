module

public import UniformTail.Multi244.Strip244Hull0
public import UniformTail.Multi244.Strip244Hull1
public import UniformTail.Multi244.Strip244Hull2
public import UniformTail.Multi244.Strip244Hull3
public import UniformTail.Multi244.Strip244Hull4
public import UniformTail.Multi244.Strip244Hull5
public import UniformTail.Multi244.Strip244Exit0

@[expose] public section
namespace Sharp.UniformTail.Multi244
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 7 → StripProblem index19
  | 0 => Strip244Hull0.problem
  | 1 => Strip244Hull1.problem
  | 2 => Strip244Hull2.problem
  | 3 => Strip244Hull3.problem
  | 4 => Strip244Hull4.problem
  | 5 => Strip244Hull5.problem
  | _ => Strip244Exit0.problem
theorem hulls_checked (j : Fin 7) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip244Hull0.hull_noisy
  · exact @Strip244Hull1.hull_noisy
  · exact @Strip244Hull2.hull_noisy
  · exact @Strip244Hull3.hull_noisy
  · exact @Strip244Hull4.hull_noisy
  · exact @Strip244Hull5.hull_noisy
  · exact @Strip244Exit0.hull_noisy

end Sharp.UniformTail.Multi244
