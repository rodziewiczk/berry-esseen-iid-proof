module

public import UniformTail.Multi221.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band09

@[expose] public section
namespace Sharp.UniformTail.Multi221
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths09 : List (List (Fin 10)) := [[0,1,8],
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
[0,1,8],
[0,1,8],
[0,1,8],
[0,1,8],
[0,1,8],
[0,1,8],
[0,3,8],
[0,3,8],
[0,3,8],
[0,3,8],
[0,3,8],
[0,3,8]]
private theorem checked09 : pathChecks 221 problemAt (stripRows Windows.band09 221) paths09 := by decide +kernel
theorem rows09 : ∀ a ∈ stripRows Windows.band09 221, NoisyRowExcluded 221 a :=
  excluded_by_paths (@hulls_checked) checked09

end Sharp.UniformTail.Multi221
