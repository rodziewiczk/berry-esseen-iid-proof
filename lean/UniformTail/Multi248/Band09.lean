module

public import UniformTail.Multi248.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band09

@[expose] public section
namespace Sharp.UniformTail.Multi248
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths09 : List (List (Fin 5)) := [[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,2,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3]]
private theorem checked09 : pathChecks 248 problemAt (stripRows Windows.band09 248) paths09 := by decide +kernel
theorem rows09 : ∀ a ∈ stripRows Windows.band09 248, NoisyRowExcluded 248 a :=
  excluded_by_paths (@hulls_checked) checked09

end Sharp.UniformTail.Multi248
