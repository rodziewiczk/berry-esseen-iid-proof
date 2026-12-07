module

public import UniformTail.Multi220.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band13

@[expose] public section
namespace Sharp.UniformTail.Multi220
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths13 : List (List (Fin 12)) := [[0,10,9],
[0,10,9],
[0,10,9],
[0,4,9],
[0,10,9],
[0,10,9],
[0,10,9],
[0,10,9],
[0,4,9],
[0,4,9],
[0,4,9],
[0,10,9],
[0,10,9],
[0,10,9],
[0,10,9],
[0,10,9],
[0,10,9],
[0,2,3,9],
[0,4,9],
[0,4,9],
[0,4,9],
[0,4,9],
[0,11,9],
[0,11,9],
[0,11,9],
[0,11,9],
[0,2,3,9],
[0,2,3,9],
[0,4,9],
[0,4,9],
[0,4,9],
[0,4,9],
[0,4,9],
[0,4,9],
[0,2,3,9],
[0,2,3,9],
[0,2,3,9],
[0,6,9],
[0,6,9],
[0,6,9],
[0,6,9],
[0,6,9],
[0,6,9],
[0,7,9],
[0,7,9],
[0,7,9],
[0,7,9],
[0,6,9],
[0,6,9],
[0,6,9],
[0,6,9],
[0,6,9],
[0,8,9],
[0,8,9],
[0,8,9],
[0,8,9],
[0,8,9],
[0,8,9],
[0,8,9],
[0,8,9],
[0,8,9]]
private theorem checked13 : pathChecks 220 problemAt (stripRows Windows.band13 220) paths13 := by decide +kernel
theorem rows13 : ∀ a ∈ stripRows Windows.band13 220, NoisyRowExcluded 220 a :=
  excluded_by_paths (@hulls_checked) checked13

end Sharp.UniformTail.Multi220
