module

public import UniformTail.Multi276.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band13

@[expose] public section
namespace Sharp.UniformTail.Multi276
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
[0,1],
[0,1]]
private theorem checked13 : pathChecks 276 problemAt (stripRows Windows.band13 276) paths13 := by decide +kernel
theorem rows13 : ∀ a ∈ stripRows Windows.band13 276, NoisyRowExcluded 276 a :=
  excluded_by_paths (@hulls_checked) checked13

end Sharp.UniformTail.Multi276
