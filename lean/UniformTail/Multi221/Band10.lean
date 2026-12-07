module

public import UniformTail.Multi221.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band10

@[expose] public section
namespace Sharp.UniformTail.Multi221
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths10 : List (List (Fin 10)) := [[0,1,8],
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
[0,3,8],
[0,3,8],
[0,3,8],
[0,3,8],
[0,3,8],
[0,3,8],
[0,3,8],
[0,3,8],
[0,3,8]]
private theorem checked10 : pathChecks 221 problemAt (stripRows Windows.band10 221) paths10 := by decide +kernel
theorem rows10 : ∀ a ∈ stripRows Windows.band10 221, NoisyRowExcluded 221 a :=
  excluded_by_paths (@hulls_checked) checked10

end Sharp.UniformTail.Multi221
