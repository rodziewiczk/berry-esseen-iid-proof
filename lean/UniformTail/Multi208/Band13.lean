module

public import UniformTail.Multi208.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band13

@[expose] public section
namespace Sharp.UniformTail.Multi208
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths13 : List (List (Fin 6)) := [[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,2,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,3,5],
[0,3,5],
[0,3,5],
[0,3,5],
[0,3,5],
[0,3,5],
[0,4,5],
[0,4,5],
[0,4,5],
[0,4,5],
[0,4,5],
[0,4,5],
[0,4,5]]
private theorem checked13 : pathChecks 208 problemAt (stripRows Windows.band13 208) paths13 := by decide +kernel
theorem rows13 : ∀ a ∈ stripRows Windows.band13 208, NoisyRowExcluded 208 a :=
  excluded_by_paths (@hulls_checked) checked13

end Sharp.UniformTail.Multi208
