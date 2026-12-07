module

public import UniformTail.Multi219.Strip219Hull0
public import UniformTail.Multi219.Strip219Hull1
public import UniformTail.Multi219.Strip219Hull2
public import UniformTail.Multi219.Strip219Hull3
public import UniformTail.Multi219.Strip219Hull4
public import UniformTail.Multi219.Strip219Hull5
public import UniformTail.Multi219.Strip219Hull6
public import UniformTail.Multi219.Strip219Hull7
public import UniformTail.Multi219.Strip219Hull8
public import UniformTail.Multi219.Strip219Hull9

@[expose] public section
namespace Sharp.UniformTail.Multi219
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 10 → StripProblem index19
  | 0 => Strip219Hull0.problem
  | 1 => Strip219Hull1.problem
  | 2 => Strip219Hull2.problem
  | 3 => Strip219Hull3.problem
  | 4 => Strip219Hull4.problem
  | 5 => Strip219Hull5.problem
  | 6 => Strip219Hull6.problem
  | 7 => Strip219Hull7.problem
  | 8 => Strip219Hull8.problem
  | _ => Strip219Hull9.problem
theorem hulls_checked (j : Fin 10) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip219Hull0.hull_noisy
  · exact @Strip219Hull1.hull_noisy
  · exact @Strip219Hull2.hull_noisy
  · exact @Strip219Hull3.hull_noisy
  · exact @Strip219Hull4.hull_noisy
  · exact @Strip219Hull5.hull_noisy
  · exact @Strip219Hull6.hull_noisy
  · exact @Strip219Hull7.hull_noisy
  · exact @Strip219Hull8.hull_noisy
  · exact @Strip219Hull9.hull_noisy

end Sharp.UniformTail.Multi219
