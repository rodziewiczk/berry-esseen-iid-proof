module

public import UniformTail.Multi223.Strip223Hull0
public import UniformTail.Multi223.Strip223Hull1
public import UniformTail.Multi223.Strip223Hull2
public import UniformTail.Multi223.Strip223Hull3
public import UniformTail.Multi223.Strip223Hull4
public import UniformTail.Multi223.Strip223Hull5
public import UniformTail.Multi223.Strip223Hull6
public import UniformTail.Multi223.Strip223Hull7

@[expose] public section
namespace Sharp.UniformTail.Multi223
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 8 → StripProblem index19
  | 0 => Strip223Hull0.problem
  | 1 => Strip223Hull1.problem
  | 2 => Strip223Hull2.problem
  | 3 => Strip223Hull3.problem
  | 4 => Strip223Hull4.problem
  | 5 => Strip223Hull5.problem
  | 6 => Strip223Hull6.problem
  | _ => Strip223Hull7.problem
theorem hulls_checked (j : Fin 8) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip223Hull0.hull_noisy
  · exact @Strip223Hull1.hull_noisy
  · exact @Strip223Hull2.hull_noisy
  · exact @Strip223Hull3.hull_noisy
  · exact @Strip223Hull4.hull_noisy
  · exact @Strip223Hull5.hull_noisy
  · exact @Strip223Hull6.hull_noisy
  · exact @Strip223Hull7.hull_noisy

end Sharp.UniformTail.Multi223
