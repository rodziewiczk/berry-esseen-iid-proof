module

public import UniformTail.Multi234.Strip234Hull0
public import UniformTail.Multi234.Strip234Hull1
public import UniformTail.Multi234.Strip234Hull2
public import UniformTail.Multi234.Strip234Hull3
public import UniformTail.Multi234.Strip234Hull4
public import UniformTail.Multi234.Strip234Hull5
public import UniformTail.Multi234.Strip234Hull6

@[expose] public section
namespace Sharp.UniformTail.Multi234
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 7 → StripProblem index19
  | 0 => Strip234Hull0.problem
  | 1 => Strip234Hull1.problem
  | 2 => Strip234Hull2.problem
  | 3 => Strip234Hull3.problem
  | 4 => Strip234Hull4.problem
  | 5 => Strip234Hull5.problem
  | _ => Strip234Hull6.problem
theorem hulls_checked (j : Fin 7) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip234Hull0.hull_noisy
  · exact @Strip234Hull1.hull_noisy
  · exact @Strip234Hull2.hull_noisy
  · exact @Strip234Hull3.hull_noisy
  · exact @Strip234Hull4.hull_noisy
  · exact @Strip234Hull5.hull_noisy
  · exact @Strip234Hull6.hull_noisy

end Sharp.UniformTail.Multi234
