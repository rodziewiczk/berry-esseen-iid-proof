module

public import UniformTail.Multi238.Strip238Hull0
public import UniformTail.Multi238.Strip238Hull1
public import UniformTail.Multi238.Strip238Hull2
public import UniformTail.Multi238.Strip238Hull3
public import UniformTail.Multi238.Strip238Hull4
public import UniformTail.Multi238.Strip238Hull5
public import UniformTail.Multi238.Strip238Exit0

@[expose] public section
namespace Sharp.UniformTail.Multi238
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 7 → StripProblem index19
  | 0 => Strip238Hull0.problem
  | 1 => Strip238Hull1.problem
  | 2 => Strip238Hull2.problem
  | 3 => Strip238Hull3.problem
  | 4 => Strip238Hull4.problem
  | 5 => Strip238Hull5.problem
  | _ => Strip238Exit0.problem
theorem hulls_checked (j : Fin 7) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip238Hull0.hull_noisy
  · exact @Strip238Hull1.hull_noisy
  · exact @Strip238Hull2.hull_noisy
  · exact @Strip238Hull3.hull_noisy
  · exact @Strip238Hull4.hull_noisy
  · exact @Strip238Hull5.hull_noisy
  · exact @Strip238Exit0.hull_noisy

end Sharp.UniformTail.Multi238
