module

public import UniformTail.Multi216.Strip216Hull0
public import UniformTail.Multi216.Strip216Hull1
public import UniformTail.Multi216.Strip216Hull2
public import UniformTail.Multi216.Strip216Hull3
public import UniformTail.Multi216.Strip216Hull4
public import UniformTail.Multi216.Strip216Hull5
public import UniformTail.Multi216.Strip216Hull6
public import UniformTail.Multi216.Strip216Hull7

@[expose] public section
namespace Sharp.UniformTail.Multi216
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 8 → StripProblem index19
  | 0 => Strip216Hull0.problem
  | 1 => Strip216Hull1.problem
  | 2 => Strip216Hull2.problem
  | 3 => Strip216Hull3.problem
  | 4 => Strip216Hull4.problem
  | 5 => Strip216Hull5.problem
  | 6 => Strip216Hull6.problem
  | _ => Strip216Hull7.problem
theorem hulls_checked (j : Fin 8) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip216Hull0.hull_noisy
  · exact @Strip216Hull1.hull_noisy
  · exact @Strip216Hull2.hull_noisy
  · exact @Strip216Hull3.hull_noisy
  · exact @Strip216Hull4.hull_noisy
  · exact @Strip216Hull5.hull_noisy
  · exact @Strip216Hull6.hull_noisy
  · exact @Strip216Hull7.hull_noisy

end Sharp.UniformTail.Multi216
