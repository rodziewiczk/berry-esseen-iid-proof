module

public import UniformTail.Multi243.Strip243Hull0
public import UniformTail.Multi243.Strip243Hull1
public import UniformTail.Multi243.Strip243Hull2
public import UniformTail.Multi243.Strip243Hull3
public import UniformTail.Multi243.Strip243Hull4
public import UniformTail.Multi243.Strip243Hull5
public import UniformTail.Multi243.Strip243Hull6

@[expose] public section
namespace Sharp.UniformTail.Multi243
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 7 → StripProblem index19
  | 0 => Strip243Hull0.problem
  | 1 => Strip243Hull1.problem
  | 2 => Strip243Hull2.problem
  | 3 => Strip243Hull3.problem
  | 4 => Strip243Hull4.problem
  | 5 => Strip243Hull5.problem
  | _ => Strip243Hull6.problem
theorem hulls_checked (j : Fin 7) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip243Hull0.hull_noisy
  · exact @Strip243Hull1.hull_noisy
  · exact @Strip243Hull2.hull_noisy
  · exact @Strip243Hull3.hull_noisy
  · exact @Strip243Hull4.hull_noisy
  · exact @Strip243Hull5.hull_noisy
  · exact @Strip243Hull6.hull_noisy

end Sharp.UniformTail.Multi243
