module

public import UniformTail.Multi262.Strip262Hull0
public import UniformTail.Multi262.Strip262Hull1
public import UniformTail.Multi262.Strip262Hull2

@[expose] public section
namespace Sharp.UniformTail.Multi262
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 3 → StripProblem index19
  | 0 => Strip262Hull0.problem
  | 1 => Strip262Hull1.problem
  | _ => Strip262Hull2.problem
theorem hulls_checked (j : Fin 3) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip262Hull0.hull_noisy
  · exact @Strip262Hull1.hull_noisy
  · exact @Strip262Hull2.hull_noisy

end Sharp.UniformTail.Multi262
