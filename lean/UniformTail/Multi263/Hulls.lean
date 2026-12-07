module

public import UniformTail.Multi263.Strip263Hull0
public import UniformTail.Multi263.Strip263Hull1
public import UniformTail.Multi263.Strip263Hull2

@[expose] public section
namespace Sharp.UniformTail.Multi263
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 3 → StripProblem index19
  | 0 => Strip263Hull0.problem
  | 1 => Strip263Hull1.problem
  | _ => Strip263Hull2.problem
theorem hulls_checked (j : Fin 3) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip263Hull0.hull_noisy
  · exact @Strip263Hull1.hull_noisy
  · exact @Strip263Hull2.hull_noisy

end Sharp.UniformTail.Multi263
