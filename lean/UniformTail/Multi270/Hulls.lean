module

public import UniformTail.Multi270.Strip270Hull0
public import UniformTail.Multi270.Strip270Hull1
public import UniformTail.Multi270.Strip270Hull2

@[expose] public section
namespace Sharp.UniformTail.Multi270
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 3 → StripProblem index19
  | 0 => Strip270Hull0.problem
  | 1 => Strip270Hull1.problem
  | _ => Strip270Hull2.problem
theorem hulls_checked (j : Fin 3) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip270Hull0.hull_noisy
  · exact @Strip270Hull1.hull_noisy
  · exact @Strip270Hull2.hull_noisy

end Sharp.UniformTail.Multi270
