module

public import UniformTail.Multi248.Strip248Hull0
public import UniformTail.Multi248.Strip248Hull1
public import UniformTail.Multi248.Strip248Hull2
public import UniformTail.Multi248.Strip248Hull3
public import UniformTail.Multi248.Strip248Exit0

@[expose] public section
namespace Sharp.UniformTail.Multi248
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 5 → StripProblem index19
  | 0 => Strip248Hull0.problem
  | 1 => Strip248Hull1.problem
  | 2 => Strip248Hull2.problem
  | 3 => Strip248Hull3.problem
  | _ => Strip248Exit0.problem
theorem hulls_checked (j : Fin 5) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip248Hull0.hull_noisy
  · exact @Strip248Hull1.hull_noisy
  · exact @Strip248Hull2.hull_noisy
  · exact @Strip248Hull3.hull_noisy
  · exact @Strip248Exit0.hull_noisy

end Sharp.UniformTail.Multi248
