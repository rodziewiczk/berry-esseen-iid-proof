module

public import UniformTail.Multi266.Strip266Hull0
public import UniformTail.Multi266.Strip266Hull1
public import UniformTail.Multi266.Strip266Hull2

@[expose] public section
namespace Sharp.UniformTail.Multi266
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 3 → StripProblem index19
  | 0 => Strip266Hull0.problem
  | 1 => Strip266Hull1.problem
  | _ => Strip266Hull2.problem
theorem hulls_checked (j : Fin 3) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip266Hull0.hull_noisy
  · exact @Strip266Hull1.hull_noisy
  · exact @Strip266Hull2.hull_noisy

end Sharp.UniformTail.Multi266
