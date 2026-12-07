module

public import UniformTail.Multi249.Strip249Hull0
public import UniformTail.Multi249.Strip249Hull1
public import UniformTail.Multi249.Strip249Hull2
public import UniformTail.Multi249.Strip249Hull3
public import UniformTail.Multi249.Strip249Exit0

@[expose] public section
namespace Sharp.UniformTail.Multi249
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 5 → StripProblem index19
  | 0 => Strip249Hull0.problem
  | 1 => Strip249Hull1.problem
  | 2 => Strip249Hull2.problem
  | 3 => Strip249Hull3.problem
  | _ => Strip249Exit0.problem
theorem hulls_checked (j : Fin 5) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip249Hull0.hull_noisy
  · exact @Strip249Hull1.hull_noisy
  · exact @Strip249Hull2.hull_noisy
  · exact @Strip249Hull3.hull_noisy
  · exact @Strip249Exit0.hull_noisy

end Sharp.UniformTail.Multi249
