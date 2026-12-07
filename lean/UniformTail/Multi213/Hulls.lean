module

public import UniformTail.Multi213.Strip213Hull0
public import UniformTail.Multi213.Strip213Hull1
public import UniformTail.Multi213.Strip213Hull2
public import UniformTail.Multi213.Strip213Hull3
public import UniformTail.Multi213.Strip213Hull4
public import UniformTail.Multi213.Strip213Hull5
public import UniformTail.Multi213.Strip213Hull6
public import UniformTail.Multi213.Strip213Hull7
public import UniformTail.Multi213.Strip213Hull8
public import UniformTail.Multi213.Strip213Hull9
public import UniformTail.Multi213.Strip213Hull10
public import UniformTail.Multi213.Strip213Hull11
public import UniformTail.Multi213.Strip213Hull12
public import UniformTail.Multi213.Strip213Hull13
public import UniformTail.Multi213.Strip213Hull14
public import UniformTail.Multi213.Strip213Exit0
public import UniformTail.Multi213.Strip213Exit1
public import UniformTail.Multi213.Strip213Exit2
public import UniformTail.Multi213.Strip213Exit3

@[expose] public section
namespace Sharp.UniformTail.Multi213
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def problemAt : Fin 19 → StripProblem index19
  | 0 => Strip213Hull0.problem
  | 1 => Strip213Hull1.problem
  | 2 => Strip213Hull2.problem
  | 3 => Strip213Hull3.problem
  | 4 => Strip213Hull4.problem
  | 5 => Strip213Hull5.problem
  | 6 => Strip213Hull6.problem
  | 7 => Strip213Hull7.problem
  | 8 => Strip213Hull8.problem
  | 9 => Strip213Hull9.problem
  | 10 => Strip213Hull10.problem
  | 11 => Strip213Hull11.problem
  | 12 => Strip213Hull12.problem
  | 13 => Strip213Hull13.problem
  | 14 => Strip213Hull14.problem
  | 15 => Strip213Exit0.problem
  | 16 => Strip213Exit1.problem
  | 17 => Strip213Exit2.problem
  | _ => Strip213Exit3.problem
theorem hulls_checked (j : Fin 19) : NoisyHullExcluded (problemAt j) := by
  fin_cases j
  · exact @Strip213Hull0.hull_noisy
  · exact @Strip213Hull1.hull_noisy
  · exact @Strip213Hull2.hull_noisy
  · exact @Strip213Hull3.hull_noisy
  · exact @Strip213Hull4.hull_noisy
  · exact @Strip213Hull5.hull_noisy
  · exact @Strip213Hull6.hull_noisy
  · exact @Strip213Hull7.hull_noisy
  · exact @Strip213Hull8.hull_noisy
  · exact @Strip213Hull9.hull_noisy
  · exact @Strip213Hull10.hull_noisy
  · exact @Strip213Hull11.hull_noisy
  · exact @Strip213Hull12.hull_noisy
  · exact @Strip213Hull13.hull_noisy
  · exact @Strip213Hull14.hull_noisy
  · exact @Strip213Exit0.hull_noisy
  · exact @Strip213Exit1.hull_noisy
  · exact @Strip213Exit2.hull_noisy
  · exact @Strip213Exit3.hull_noisy

end Sharp.UniformTail.Multi213
