module

public import UniformTail.Multi242.Strip242Hull0
public import UniformTail.Multi242.Strip242Hull1
public import UniformTail.Multi242.Strip242Hull2
public import UniformTail.Multi242.Strip242Hull3
public import UniformTail.Multi242.Strip242Hull4
public import UniformTail.Multi242.Strip242Hull5
public import UniformTail.Multi242.Strip242Hull6

@[expose] public section
namespace Sharp.UniformTail.Multi242
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 7 → StripProblem index19
  | 0 => Strip242Hull0.problem
  | 1 => Strip242Hull1.problem
  | 2 => Strip242Hull2.problem
  | 3 => Strip242Hull3.problem
  | 4 => Strip242Hull4.problem
  | 5 => Strip242Hull5.problem
  | _ => Strip242Hull6.problem
theorem hulls_checked (j : Fin 7) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip242Hull0.hull_noisy
  · exact @Strip242Hull1.hull_noisy
  · exact @Strip242Hull2.hull_noisy
  · exact @Strip242Hull3.hull_noisy
  · exact @Strip242Hull4.hull_noisy
  · exact @Strip242Hull5.hull_noisy
  · exact @Strip242Hull6.hull_noisy

end Sharp.UniformTail.Multi242
