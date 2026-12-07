module

public import UniformTail.Multi209.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band13

@[expose] public section
namespace Sharp.UniformTail.Multi209
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths13 : List (List (Fin 9)) := [[0,1,8],
[0,1,8],
[0,1,8],
[0,1,8],
[0,1,8],
[0,1,8],
[0,2,8],
[0,2,8],
[0,1,8],
[0,1,8],
[0,1,8],
[0,1,8],
[0,1,8],
[0,1,8],
[0,2,8],
[0,2,8],
[0,2,8],
[0,1,8],
[0,1,8],
[0,1,8],
[0,1,8],
[0,1,8],
[0,2,8],
[0,2,8],
[0,2,8],
[0,2,8],
[0,2,8],
[0,1,8],
[0,1,8],
[0,1,8],
[0,2,8],
[0,2,8],
[0,2,8],
[0,2,8],
[0,2,8],
[0,2,8],
[0,2,8],
[0,2,8],
[0,4,8],
[0,4,8],
[0,4,8],
[0,4,8],
[0,4,8],
[0,4,8],
[0,5,6,8],
[0,5,6,8],
[0,5,6,8],
[0,5,6,8],
[0,5,6,8],
[0,5,6,8],
[0,5,6,8]]
private theorem checked13 : pathChecks 209 problemAt (stripRows Windows.band13 209) paths13 := by decide +kernel
theorem rows13 : ∀ a ∈ stripRows Windows.band13 209, NoisyRowExcluded 209 a :=
  excluded_by_paths (@hulls_checked) checked13

end Sharp.UniformTail.Multi209
