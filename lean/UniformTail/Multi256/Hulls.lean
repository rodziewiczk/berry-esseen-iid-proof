module

public import UniformTail.Multi256.Strip256Hull0
public import UniformTail.Multi256.Strip256Hull1
public import UniformTail.Multi256.Strip256Hull2
public import UniformTail.Multi256.Strip256Exit0

@[expose] public section
namespace Sharp.UniformTail.Multi256
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 4 → StripProblem index19
  | 0 => Strip256Hull0.problem
  | 1 => Strip256Hull1.problem
  | 2 => Strip256Hull2.problem
  | _ => Strip256Exit0.problem
theorem hulls_checked (j : Fin 4) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip256Hull0.hull_noisy
  · exact @Strip256Hull1.hull_noisy
  · exact @Strip256Hull2.hull_noisy
  · exact @Strip256Exit0.hull_noisy

end Sharp.UniformTail.Multi256
