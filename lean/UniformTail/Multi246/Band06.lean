module

public import UniformTail.Multi246.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band06

@[expose] public section
namespace Sharp.UniformTail.Multi246
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths06 : List (List (Fin 6)) := [[0,1,4],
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
[0,1,4]]
private theorem checked06 : pathChecks 246 problemAt (stripRows Windows.band06 246) paths06 := by decide +kernel
theorem rows06 : ∀ a ∈ stripRows Windows.band06 246, NoisyRowExcluded 246 a :=
  excluded_by_paths (@hulls_checked) checked06

end Sharp.UniformTail.Multi246
