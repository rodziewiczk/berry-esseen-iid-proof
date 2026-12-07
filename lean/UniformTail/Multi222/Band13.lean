module

public import UniformTail.Multi222.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band13

@[expose] public section
namespace Sharp.UniformTail.Multi222
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths13 : List (List (Fin 8)) := [[0,1,7],
[0,1,7],
[0,2,7],
[0,2,7],
[0,1,7],
[0,1,7],
[0,1,7],
[0,1,7],
[0,1,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,1,7],
[0,1,7],
[0,1,7],
[0,1,7],
[0,1,7],
[0,1,7],
[0,1,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,1,7],
[0,1,7],
[0,1,7],
[0,1,7],
[0,1,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,1,7],
[0,1,7],
[0,1,7],
[0,1,7],
[0,4,7],
[0,4,7],
[0,4,7],
[0,4,7],
[0,4,7],
[0,4,7],
[0,6,7],
[0,6,7],
[0,6,7],
[0,6,7],
[0,4,7],
[0,4,7],
[0,4,7],
[0,5,7],
[0,6,7],
[0,6,7],
[0,6,7],
[0,6,7],
[0,6,7],
[0,6,7],
[0,6,7],
[0,6,7],
[0,6,7]]
private theorem checked13 : pathChecks 222 problemAt (stripRows Windows.band13 222) paths13 := by decide +kernel
theorem rows13 : ∀ a ∈ stripRows Windows.band13 222, NoisyRowExcluded 222 a :=
  excluded_by_paths (@hulls_checked) checked13

end Sharp.UniformTail.Multi222
