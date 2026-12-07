module

public import UniformTail.Multi229.Strip229Hull0
public import UniformTail.Multi229.Strip229Hull1
public import UniformTail.Multi229.Strip229Hull2
public import UniformTail.Multi229.Strip229Hull3
public import UniformTail.Multi229.Strip229Hull4
public import UniformTail.Multi229.Strip229Hull5
public import UniformTail.Multi229.Strip229Hull6

@[expose] public section
namespace Sharp.UniformTail.Multi229
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 7 → StripProblem index19
  | 0 => Strip229Hull0.problem
  | 1 => Strip229Hull1.problem
  | 2 => Strip229Hull2.problem
  | 3 => Strip229Hull3.problem
  | 4 => Strip229Hull4.problem
  | 5 => Strip229Hull5.problem
  | _ => Strip229Hull6.problem
theorem hulls_checked (j : Fin 7) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip229Hull0.hull_noisy
  · exact @Strip229Hull1.hull_noisy
  · exact @Strip229Hull2.hull_noisy
  · exact @Strip229Hull3.hull_noisy
  · exact @Strip229Hull4.hull_noisy
  · exact @Strip229Hull5.hull_noisy
  · exact @Strip229Hull6.hull_noisy

end Sharp.UniformTail.Multi229
