module

public import UniformTail.Multi211.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band13

@[expose] public section
namespace Sharp.UniformTail.Multi211
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths13 : List (List (Fin 14)) := [[0,12,10,13],
[0,12,10,13],
[0,12,10,13],
[0,12,10,13],
[0,12,10,13],
[0,12,10,13],
[0,3,10,13],
[0,3,10,13],
[0,12,10,13],
[0,12,10,13],
[0,12,10,13],
[0,12,10,13],
[0,12,10,13],
[0,12,10,13],
[0,12,10,13],
[0,3,10,13],
[0,3,10,13],
[0,3,10,13],
[0,2,10,13],
[0,2,10,13],
[0,2,10,13],
[0,2,10,13],
[0,2,10,13],
[0,3,10,13],
[0,3,10,13],
[0,3,10,13],
[0,3,10,13],
[0,3,10,13],
[0,2,10,13],
[0,2,10,13],
[0,2,10,13],
[0,2,10,13],
[0,3,10,13],
[0,3,10,13],
[0,3,10,13],
[0,3,10,13],
[0,3,10,13],
[0,3,10,13],
[0,3,10,13],
[0,3,10,13],
[0,5,10,13],
[0,5,10,13],
[0,5,10,13],
[0,5,10,13],
[0,5,10,13],
[0,5,10,13],
[0,5,10,13],
[0,6,7,8,10,13],
[0,6,7,8,10,13],
[0,6,7,8,10,13],
[0,6,7,8,10,13],
[0,6,7,8,10,13],
[0,6,7,8,10,13],
[0,6,7,8,10,13]]
private theorem checked13 : pathChecks 211 problemAt (stripRows Windows.band13 211) paths13 := by decide +kernel
theorem rows13 : ∀ a ∈ stripRows Windows.band13 211, NoisyRowExcluded 211 a :=
  excluded_by_paths (@hulls_checked) checked13

end Sharp.UniformTail.Multi211
