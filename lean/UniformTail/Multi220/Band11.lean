module

public import UniformTail.Multi220.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band11

@[expose] public section
namespace Sharp.UniformTail.Multi220
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths11 : List (List (Fin 12)) := [[0,10,9],
[0,10,9],
[0,10,9],
[0,10,9],
[0,10,9],
[0,10,9],
[0,10,9],
[0,10,9],
[0,10,9],
[0,10,9],
[0,10,9],
[0,10,9],
[0,10,9],
[0,10,9],
[0,4,9],
[0,1,9],
[0,1,9],
[0,1,9],
[0,1,9],
[0,1,9],
[0,1,9],
[0,1,9],
[0,4,9],
[0,4,9],
[0,4,9],
[0,1,9],
[0,1,9],
[0,1,9],
[0,1,9],
[0,4,9],
[0,4,9],
[0,4,9],
[0,4,9],
[0,4,9],
[0,4,9],
[0,4,9],
[0,5,9],
[0,5,9],
[0,5,9],
[0,5,9],
[0,5,9],
[0,5,9],
[0,5,9],
[0,5,9],
[0,5,9],
[0,5,9],
[0,5,9],
[0,7,9]]
private theorem checked11 : pathChecks 220 problemAt (stripRows Windows.band11 220) paths11 := by decide +kernel
theorem rows11 : ∀ a ∈ stripRows Windows.band11 220, NoisyRowExcluded 220 a :=
  excluded_by_paths (@hulls_checked) checked11

end Sharp.UniformTail.Multi220
