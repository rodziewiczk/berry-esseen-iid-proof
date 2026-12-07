module

public import UniformTail.Multi221.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band14

@[expose] public section
namespace Sharp.UniformTail.Multi221
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths14 : List (List (Fin 10)) := [[0,9,8],
[0,3,8],
[0,9,8],
[0,9,8],
[0,3,8],
[0,3,8],
[0,9,8],
[0,9,8],
[0,9,8],
[0,9,8],
[0,9,8],
[0,3,8],
[0,3,8],
[0,3,8],
[0,2,8],
[0,2,8],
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
[0,2,8],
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
[0,3,8],
[0,2,8],
[0,2,8],
[0,2,8],
[0,5,8],
[0,5,8],
[0,5,8],
[0,5,8],
[0,5,8],
[0,7,8],
[0,7,8],
[0,7,8],
[0,7,8],
[0,7,8],
[0,7,8],
[0,7,8],
[0,7,8],
[0,7,8],
[0,7,8],
[0,7,8],
[0,7,8],
[0,7,8],
[0,7,8],
[0,7,8],
[0,7,8],
[0,7,8],
[0,7,8]]
private theorem checked14 : pathChecks 221 problemAt (stripRows Windows.band14 221) paths14 := by decide +kernel
theorem rows14 : ∀ a ∈ stripRows Windows.band14 221, NoisyRowExcluded 221 a :=
  excluded_by_paths (@hulls_checked) checked14

end Sharp.UniformTail.Multi221
