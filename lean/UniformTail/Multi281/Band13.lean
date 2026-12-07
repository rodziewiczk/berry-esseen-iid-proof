module

public import UniformTail.Multi281.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band13

@[expose] public section
namespace Sharp.UniformTail.Multi281
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths13 : List (List (Fin 2)) := [[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1]]
private theorem checked13 : pathChecks 281 problemAt (stripRows Windows.band13 281) paths13 := by decide +kernel
theorem rows13 : ∀ a ∈ stripRows Windows.band13 281, NoisyRowExcluded 281 a :=
  excluded_by_paths (@hulls_checked) checked13

end Sharp.UniformTail.Multi281
