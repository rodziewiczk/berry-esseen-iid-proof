module

public import UniformTail.Multi246.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band14

@[expose] public section
namespace Sharp.UniformTail.Multi246
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths14 : List (List (Fin 6)) := [[0,5,4],
[0,5,4],
[0,5,4],
[0,5,4],
[0,5,4],
[0,1,4],
[0,1,4],
[0,5,4],
[0,5,4],
[0,5,4],
[0,5,4],
[0,5,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,5,4],
[0,5,4],
[0,5,4],
[0,5,4],
[0,5,4],
[0,5,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,5,4],
[0,5,4],
[0,5,4],
[0,5,4],
[0,5,4],
[0,5,4],
[0,5,4],
[0,5,4],
[0,5,4],
[0,5,4],
[0,5,4],
[0,5,4],
[0,5,4],
[0,5,4],
[0,5,4],
[0,5,4],
[0,5,4]]
private theorem checked14 : pathChecks 246 problemAt (stripRows Windows.band14 246) paths14 := by decide +kernel
theorem rows14 : ∀ a ∈ stripRows Windows.band14 246, NoisyRowExcluded 246 a :=
  excluded_by_paths (@hulls_checked) checked14

end Sharp.UniformTail.Multi246
