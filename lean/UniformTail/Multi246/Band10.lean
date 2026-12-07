module

public import UniformTail.Multi246.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band10

@[expose] public section
namespace Sharp.UniformTail.Multi246
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths10 : List (List (Fin 6)) := [[0,1,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,2,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,2,4],
[0,2,4],
[0,2,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,2,4],
[0,2,4],
[0,2,4],
[0,2,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,2,4],
[0,2,4],
[0,2,4],
[0,2,4],
[0,2,4],
[0,2,4],
[0,2,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,3,4],
[0,3,4],
[0,3,4],
[0,3,4],
[0,3,4],
[0,3,4],
[0,3,4],
[0,3,4],
[0,3,4],
[0,3,4],
[0,3,4],
[0,3,4],
[0,3,4],
[0,3,4],
[0,3,4],
[0,3,4],
[0,3,4],
[0,3,4],
[0,3,4],
[0,3,4],
[0,3,4],
[0,3,4],
[0,3,4]]
private theorem checked10 : pathChecks 246 problemAt (stripRows Windows.band10 246) paths10 := by decide +kernel
theorem rows10 : ∀ a ∈ stripRows Windows.band10 246, NoisyRowExcluded 246 a :=
  excluded_by_paths (@hulls_checked) checked10

end Sharp.UniformTail.Multi246
