module

public import UniformTail.Multi255.Strip255Hull0
public import UniformTail.Multi255.Strip255Hull1
public import UniformTail.Multi255.Strip255Hull2
public import UniformTail.Multi255.Strip255Exit0

@[expose] public section
namespace Sharp.UniformTail.Multi255
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 4 → StripProblem index19
  | 0 => Strip255Hull0.problem
  | 1 => Strip255Hull1.problem
  | 2 => Strip255Hull2.problem
  | _ => Strip255Exit0.problem
theorem hulls_checked (j : Fin 4) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip255Hull0.hull_noisy
  · exact @Strip255Hull1.hull_noisy
  · exact @Strip255Hull2.hull_noisy
  · exact @Strip255Exit0.hull_noisy

end Sharp.UniformTail.Multi255
