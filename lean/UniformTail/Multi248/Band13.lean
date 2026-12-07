module

public import UniformTail.Multi248.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band13

@[expose] public section
namespace Sharp.UniformTail.Multi248
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths13 : List (List (Fin 5)) := [[0,1,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,1,3],
[0,1,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3]]
private theorem checked13 : pathChecks 248 problemAt (stripRows Windows.band13 248) paths13 := by decide +kernel
theorem rows13 : ∀ a ∈ stripRows Windows.band13 248, NoisyRowExcluded 248 a :=
  excluded_by_paths (@hulls_checked) checked13

end Sharp.UniformTail.Multi248
