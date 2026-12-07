module

public import UniformTail.Multi215.Strip215Hull0
public import UniformTail.Multi215.Strip215Hull1
public import UniformTail.Multi215.Strip215Hull2
public import UniformTail.Multi215.Strip215Hull3
public import UniformTail.Multi215.Strip215Hull4
public import UniformTail.Multi215.Strip215Hull5
public import UniformTail.Multi215.Strip215Hull6
public import UniformTail.Multi215.Strip215Hull7
public import UniformTail.Multi215.Strip215Hull8
public import UniformTail.Multi215.Strip215Hull9
public import UniformTail.Multi215.Strip215Hull10
public import UniformTail.Multi215.Strip215Hull11
public import UniformTail.Multi215.Strip215Hull12
public import UniformTail.Multi215.Strip215Exit0
public import UniformTail.Multi215.Strip215Exit1
public import UniformTail.Multi215.Strip215Exit2
public import UniformTail.Multi215.Strip215Exit3

@[expose] public section
namespace Sharp.UniformTail.Multi215
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 17 → StripProblem index19
  | 0 => Strip215Hull0.problem
  | 1 => Strip215Hull1.problem
  | 2 => Strip215Hull2.problem
  | 3 => Strip215Hull3.problem
  | 4 => Strip215Hull4.problem
  | 5 => Strip215Hull5.problem
  | 6 => Strip215Hull6.problem
  | 7 => Strip215Hull7.problem
  | 8 => Strip215Hull8.problem
  | 9 => Strip215Hull9.problem
  | 10 => Strip215Hull10.problem
  | 11 => Strip215Hull11.problem
  | 12 => Strip215Hull12.problem
  | 13 => Strip215Exit0.problem
  | 14 => Strip215Exit1.problem
  | 15 => Strip215Exit2.problem
  | _ => Strip215Exit3.problem
theorem hulls_checked (j : Fin 17) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip215Hull0.hull_noisy
  · exact @Strip215Hull1.hull_noisy
  · exact @Strip215Hull2.hull_noisy
  · exact @Strip215Hull3.hull_noisy
  · exact @Strip215Hull4.hull_noisy
  · exact @Strip215Hull5.hull_noisy
  · exact @Strip215Hull6.hull_noisy
  · exact @Strip215Hull7.hull_noisy
  · exact @Strip215Hull8.hull_noisy
  · exact @Strip215Hull9.hull_noisy
  · exact @Strip215Hull10.hull_noisy
  · exact @Strip215Hull11.hull_noisy
  · exact @Strip215Hull12.hull_noisy
  · exact @Strip215Exit0.hull_noisy
  · exact @Strip215Exit1.hull_noisy
  · exact @Strip215Exit2.hull_noisy
  · exact @Strip215Exit3.hull_noisy

end Sharp.UniformTail.Multi215
