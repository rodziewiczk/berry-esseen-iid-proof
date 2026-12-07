module

public import UniformTail.Multi212.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band11

@[expose] public section
namespace Sharp.UniformTail.Multi212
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
private theorem checked11 : pathChecks 212 problemAt (stripRows Windows.band11 212) paths11 := by decide +kernel
theorem rows11 : ∀ a ∈ stripRows Windows.band11 212, NoisyRowExcluded 212 a :=
  excluded_by_paths (@hulls_checked) checked11

end Sharp.UniformTail.Multi212
