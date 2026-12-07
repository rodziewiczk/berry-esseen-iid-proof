module

public import UniformTail.Multi209.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band11

@[expose] public section
namespace Sharp.UniformTail.Multi209
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths11 : List (List (Fin 9)) := [[0,1,8],
[0,1,8],
[0,1,8],
[0,1,8],
[0,1,8],
[0,1,8],
[0,1,8],
[0,1,8],
[0,1,8],
[0,1,8],
[0,1,8],
[0,1,8],
[0,1,8],
[0,1,8],
[0,1,8],
[0,2,8],
[0,1,8],
[0,1,8],
[0,1,8],
[0,2,8],
[0,2,8],
[0,2,8],
[0,2,8],
[0,2,8],
[0,3,8],
[0,3,8],
[0,3,8],
[0,3,8],
[0,3,8],
[0,3,8],
[0,3,8]]
private theorem checked11 : pathChecks 209 problemAt (stripRows Windows.band11 209) paths11 := by decide +kernel
theorem rows11 : ∀ a ∈ stripRows Windows.band11 209, NoisyRowExcluded 209 a :=
  excluded_by_paths (@hulls_checked) checked11

end Sharp.UniformTail.Multi209
