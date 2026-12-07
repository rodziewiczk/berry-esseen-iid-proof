module

public import UniformTail.Multi261.Strip261Hull0
public import UniformTail.Multi261.Strip261Hull1
public import UniformTail.Multi261.Strip261Hull2

@[expose] public section
namespace Sharp.UniformTail.Multi261
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 3 → StripProblem index19
  | 0 => Strip261Hull0.problem
  | 1 => Strip261Hull1.problem
  | _ => Strip261Hull2.problem
theorem hulls_checked (j : Fin 3) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip261Hull0.hull_noisy
  · exact @Strip261Hull1.hull_noisy
  · exact @Strip261Hull2.hull_noisy

end Sharp.UniformTail.Multi261
