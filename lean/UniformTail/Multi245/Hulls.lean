module

public import UniformTail.Multi245.Strip245Hull0
public import UniformTail.Multi245.Strip245Hull1
public import UniformTail.Multi245.Strip245Hull2
public import UniformTail.Multi245.Strip245Hull3
public import UniformTail.Multi245.Strip245Hull4
public import UniformTail.Multi245.Strip245Hull5
public import UniformTail.Multi245.Strip245Exit0

@[expose] public section
namespace Sharp.UniformTail.Multi245
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 7 → StripProblem index19
  | 0 => Strip245Hull0.problem
  | 1 => Strip245Hull1.problem
  | 2 => Strip245Hull2.problem
  | 3 => Strip245Hull3.problem
  | 4 => Strip245Hull4.problem
  | 5 => Strip245Hull5.problem
  | _ => Strip245Exit0.problem
theorem hulls_checked (j : Fin 7) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip245Hull0.hull_noisy
  · exact @Strip245Hull1.hull_noisy
  · exact @Strip245Hull2.hull_noisy
  · exact @Strip245Hull3.hull_noisy
  · exact @Strip245Hull4.hull_noisy
  · exact @Strip245Hull5.hull_noisy
  · exact @Strip245Exit0.hull_noisy

end Sharp.UniformTail.Multi245
