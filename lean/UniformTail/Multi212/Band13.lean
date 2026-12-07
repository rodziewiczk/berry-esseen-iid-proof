module

public import UniformTail.Multi212.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band13

@[expose] public section
namespace Sharp.UniformTail.Multi212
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
[0,6,7,8,10,13],
[0,6,7,8,10,13],
[0,6,7,8,10,13],
[0,6,7,8,10,13],
[0,9,10,13],
[0,9,10,13],
[0,9,10,13],
[0,9,10,13]]
private theorem checked13 : pathChecks 212 problemAt (stripRows Windows.band13 212) paths13 := by decide +kernel
theorem rows13 : ∀ a ∈ stripRows Windows.band13 212, NoisyRowExcluded 212 a :=
  excluded_by_paths (@hulls_checked) checked13

end Sharp.UniformTail.Multi212
