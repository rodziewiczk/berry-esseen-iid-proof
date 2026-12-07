module

public import UniformTail.Multi250.Strip250Hull0
public import UniformTail.Multi250.Strip250Hull1
public import UniformTail.Multi250.Strip250Hull2
public import UniformTail.Multi250.Strip250Hull3
public import UniformTail.Multi250.Strip250Exit0

@[expose] public section
namespace Sharp.UniformTail.Multi250
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 5 → StripProblem index19
  | 0 => Strip250Hull0.problem
  | 1 => Strip250Hull1.problem
  | 2 => Strip250Hull2.problem
  | 3 => Strip250Hull3.problem
  | _ => Strip250Exit0.problem
theorem hulls_checked (j : Fin 5) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip250Hull0.hull_noisy
  · exact @Strip250Hull1.hull_noisy
  · exact @Strip250Hull2.hull_noisy
  · exact @Strip250Hull3.hull_noisy
  · exact @Strip250Exit0.hull_noisy

end Sharp.UniformTail.Multi250
