module

public import UniformTail.Multi206.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band11

@[expose] public section
namespace Sharp.UniformTail.Multi206
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths11 : List (List (Fin 5)) := [[0,1,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,2,4],
[0,2,4],
[0,2,4],
[0,2,4],
[0,2,4],
[0,2,4],
[0,2,4],
[0,2,4],
[0,2,4],
[0,2,4]]
private theorem checked11 : pathChecks 206 problemAt (stripRows Windows.band11 206) paths11 := by decide +kernel
theorem rows11 : ∀ a ∈ stripRows Windows.band11 206, NoisyRowExcluded 206 a :=
  excluded_by_paths (@hulls_checked) checked11

end Sharp.UniformTail.Multi206
