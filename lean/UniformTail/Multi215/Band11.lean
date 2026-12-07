module

public import UniformTail.Multi215.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band11

@[expose] public section
namespace Sharp.UniformTail.Multi215
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths11 : List (List (Fin 17)) := [[0,13,12,16],
[0,13,12,16],
[0,13,12,16],
[0,13,12,16],
[0,13,12,16],
[0,13,12,16],
[0,13,12,16],
[0,13,12,16],
[0,13,12,16],
[0,13,12,16],
[0,13,12,16],
[0,13,12,16],
[0,13,12,16],
[0,13,12,16],
[0,13,12,16],
[0,13,12,16],
[0,13,12,16],
[0,13,12,16],
[0,13,12,16],
[0,3,12,16],
[0,3,12,16],
[0,13,12,16],
[0,13,12,16],
[0,13,12,16],
[0,13,12,16],
[0,3,12,16],
[0,3,12,16],
[0,3,12,16],
[0,3,12,16],
[0,3,12,16],
[0,5,12,16],
[0,5,12,16],
[0,5,12,16],
[0,5,12,16],
[0,5,12,16],
[0,5,12,16],
[0,5,12,16],
[0,5,12,16],
[0,5,12,16],
[0,5,12,16],
[0,5,12,16]]
private theorem checked11 : pathChecks 215 problemAt (stripRows Windows.band11 215) paths11 := by decide +kernel
theorem rows11 : ∀ a ∈ stripRows Windows.band11 215, NoisyRowExcluded 215 a :=
  excluded_by_paths (@hulls_checked) checked11

end Sharp.UniformTail.Multi215
