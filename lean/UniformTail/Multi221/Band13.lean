module

public import UniformTail.Multi221.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band13

@[expose] public section
namespace Sharp.UniformTail.Multi221
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths13 : List (List (Fin 10)) := [[0,9,8],
[0,9,8],
[0,9,8],
[0,3,8],
[0,9,8],
[0,9,8],
[0,9,8],
[0,9,8],
[0,3,8],
[0,3,8],
[0,3,8],
[0,9,8],
[0,9,8],
[0,9,8],
[0,9,8],
[0,9,8],
[0,9,8],
[0,9,8],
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
[0,2,8],
[0,2,8],
[0,2,8],
[0,5,8],
[0,5,8],
[0,5,8],
[0,5,8],
[0,5,8],
[0,5,8],
[0,6,8],
[0,6,8],
[0,6,8],
[0,6,8],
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
[0,7,8]]
private theorem checked13 : pathChecks 221 problemAt (stripRows Windows.band13 221) paths13 := by decide +kernel
theorem rows13 : ∀ a ∈ stripRows Windows.band13 221, NoisyRowExcluded 221 a :=
  excluded_by_paths (@hulls_checked) checked13

end Sharp.UniformTail.Multi221
