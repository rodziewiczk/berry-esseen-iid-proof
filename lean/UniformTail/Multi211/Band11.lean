module

public import UniformTail.Multi211.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band11

@[expose] public section
namespace Sharp.UniformTail.Multi211
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths11 : List (List (Fin 14)) := [[0,11,10,13],
[0,11,10,13],
[0,11,10,13],
[0,11,10,13],
[0,11,10,13],
[0,11,10,13],
[0,11,10,13],
[0,11,10,13],
[0,11,10,13],
[0,11,10,13],
[0,11,10,13],
[0,11,10,13],
[0,11,10,13],
[0,11,10,13],
[0,11,10,13],
[0,11,10,13],
[0,11,10,13],
[0,3,10,13],
[0,3,10,13],
[0,11,10,13],
[0,11,10,13],
[0,11,10,13],
[0,11,10,13],
[0,3,10,13],
[0,3,10,13],
[0,3,10,13],
[0,3,10,13],
[0,3,10,13],
[0,4,10,13],
[0,4,10,13],
[0,4,10,13],
[0,4,10,13],
[0,4,10,13],
[0,4,10,13],
[0,4,10,13],
[0,4,10,13]]
private theorem checked11 : pathChecks 211 problemAt (stripRows Windows.band11 211) paths11 := by decide +kernel
theorem rows11 : ∀ a ∈ stripRows Windows.band11 211, NoisyRowExcluded 211 a :=
  excluded_by_paths (@hulls_checked) checked11

end Sharp.UniformTail.Multi211
