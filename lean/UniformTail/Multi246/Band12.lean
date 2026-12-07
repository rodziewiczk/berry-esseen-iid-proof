module

public import UniformTail.Multi246.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band12

@[expose] public section
namespace Sharp.UniformTail.Multi246
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths12 : List (List (Fin 6)) := [[0,1,4],
[0,5,4],
[0,5,4],
[0,1,4],
[0,1,4],
[0,1,4],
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
[0,1,4],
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
[0,5,4],
[0,5,4],
[0,5,4],
[0,5,4],
[0,5,4]]
private theorem checked12 : pathChecks 246 problemAt (stripRows Windows.band12 246) paths12 := by decide +kernel
theorem rows12 : ∀ a ∈ stripRows Windows.band12 246, NoisyRowExcluded 246 a :=
  excluded_by_paths (@hulls_checked) checked12

end Sharp.UniformTail.Multi246
