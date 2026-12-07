module

public import UniformTail.Multi268.Strip268Hull0
public import UniformTail.Multi268.Strip268Hull1
public import UniformTail.Multi268.Strip268Hull2

@[expose] public section
namespace Sharp.UniformTail.Multi268
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 3 → StripProblem index19
  | 0 => Strip268Hull0.problem
  | 1 => Strip268Hull1.problem
  | _ => Strip268Hull2.problem
theorem hulls_checked (j : Fin 3) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip268Hull0.hull_noisy
  · exact @Strip268Hull1.hull_noisy
  · exact @Strip268Hull2.hull_noisy

end Sharp.UniformTail.Multi268
