module

public import UniformTail.Multi214.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band13

@[expose] public section
namespace Sharp.UniformTail.Multi214
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths13 : List (List (Fin 18)) := [[0,15,13,17],
[0,15,13,17],
[0,15,13,17],
[0,15,13,17],
[0,15,13,17],
[0,15,13,17],
[0,15,13,17],
[0,4,13,17],
[0,4,13,17],
[0,15,13,17],
[0,15,13,17],
[0,15,13,17],
[0,15,13,17],
[0,15,13,17],
[0,15,13,17],
[0,15,13,17],
[0,4,13,17],
[0,4,13,17],
[0,4,13,17],
[0,16,13,17],
[0,16,13,17],
[0,16,13,17],
[0,16,13,17],
[0,1,2,3,13,17],
[0,1,2,3,13,17],
[0,4,13,17],
[0,4,13,17],
[0,4,13,17],
[0,4,13,17],
[0,4,13,17],
[0,16,13,17],
[0,1,2,3,13,17],
[0,1,2,3,13,17],
[0,4,13,17],
[0,4,13,17],
[0,4,13,17],
[0,4,13,17],
[0,4,13,17],
[0,4,13,17],
[0,4,13,17],
[0,4,13,17],
[0,12,13,17],
[0,6,7,8,13,17],
[0,6,7,8,13,17],
[0,6,7,8,13,17],
[0,6,7,8,13,17],
[0,6,7,8,13,17],
[0,6,7,8,13,17],
[0,9,10,11,13,17],
[0,9,10,11,13,17],
[0,9,10,11,13,17],
[0,9,10,11,13,17],
[0,12,13,17],
[0,12,13,17],
[0,12,13,17],
[0,12,13,17]]
private theorem checked13 : pathChecks 214 problemAt (stripRows Windows.band13 214) paths13 := by decide +kernel
theorem rows13 : ∀ a ∈ stripRows Windows.band13 214, NoisyRowExcluded 214 a :=
  excluded_by_paths (@hulls_checked) checked13

end Sharp.UniformTail.Multi214
