module

public import UniformTail.Multi215.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band13

@[expose] public section
namespace Sharp.UniformTail.Multi215
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths13 : List (List (Fin 17)) := [[0,14,12,16],
[0,14,12,16],
[0,14,12,16],
[0,14,12,16],
[0,14,12,16],
[0,14,12,16],
[0,14,12,16],
[0,4,12,16],
[0,4,12,16],
[0,14,12,16],
[0,14,12,16],
[0,14,12,16],
[0,14,12,16],
[0,14,12,16],
[0,14,12,16],
[0,14,12,16],
[0,4,12,16],
[0,4,12,16],
[0,4,12,16],
[0,15,12,16],
[0,15,12,16],
[0,15,12,16],
[0,15,12,16],
[0,1,2,12,16],
[0,1,2,12,16],
[0,4,12,16],
[0,4,12,16],
[0,4,12,16],
[0,4,12,16],
[0,4,12,16],
[0,15,12,16],
[0,1,2,12,16],
[0,1,2,12,16],
[0,4,12,16],
[0,4,12,16],
[0,4,12,16],
[0,4,12,16],
[0,4,12,16],
[0,4,12,16],
[0,4,12,16],
[0,4,12,16],
[0,11,12,16],
[0,6,7,12,16],
[0,6,7,12,16],
[0,6,7,12,16],
[0,6,7,12,16],
[0,6,7,12,16],
[0,8,9,10,12,16],
[0,8,9,10,12,16],
[0,8,9,10,12,16],
[0,8,9,10,12,16],
[0,8,9,10,12,16],
[0,11,12,16],
[0,11,12,16],
[0,11,12,16],
[0,11,12,16]]
private theorem checked13 : pathChecks 215 problemAt (stripRows Windows.band13 215) paths13 := by decide +kernel
theorem rows13 : ∀ a ∈ stripRows Windows.band13 215, NoisyRowExcluded 215 a :=
  excluded_by_paths (@hulls_checked) checked13

end Sharp.UniformTail.Multi215
