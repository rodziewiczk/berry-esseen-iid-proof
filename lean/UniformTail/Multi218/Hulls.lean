module

public import UniformTail.Multi218.Strip218Hull0
public import UniformTail.Multi218.Strip218Hull1
public import UniformTail.Multi218.Strip218Hull2
public import UniformTail.Multi218.Strip218Hull3
public import UniformTail.Multi218.Strip218Hull4
public import UniformTail.Multi218.Strip218Hull5
public import UniformTail.Multi218.Strip218Hull6
public import UniformTail.Multi218.Strip218Hull7

@[expose] public section
namespace Sharp.UniformTail.Multi218
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 8 → StripProblem index19
  | 0 => Strip218Hull0.problem
  | 1 => Strip218Hull1.problem
  | 2 => Strip218Hull2.problem
  | 3 => Strip218Hull3.problem
  | 4 => Strip218Hull4.problem
  | 5 => Strip218Hull5.problem
  | 6 => Strip218Hull6.problem
  | _ => Strip218Hull7.problem
theorem hulls_checked (j : Fin 8) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip218Hull0.hull_noisy
  · exact @Strip218Hull1.hull_noisy
  · exact @Strip218Hull2.hull_noisy
  · exact @Strip218Hull3.hull_noisy
  · exact @Strip218Hull4.hull_noisy
  · exact @Strip218Hull5.hull_noisy
  · exact @Strip218Hull6.hull_noisy
  · exact @Strip218Hull7.hull_noisy

end Sharp.UniformTail.Multi218
