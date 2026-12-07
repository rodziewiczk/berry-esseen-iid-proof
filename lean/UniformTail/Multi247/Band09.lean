module

public import UniformTail.Multi247.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band09

@[expose] public section
namespace Sharp.UniformTail.Multi247
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths09 : List (List (Fin 6)) := [[0,1,4],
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
[0,2,4],
[0,2,4],
[0,2,4],
[0,2,4],
[0,2,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,2,4],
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
private theorem checked09 : pathChecks 247 problemAt (stripRows Windows.band09 247) paths09 := by decide +kernel
theorem rows09 : ∀ a ∈ stripRows Windows.band09 247, NoisyRowExcluded 247 a :=
  excluded_by_paths (@hulls_checked) checked09

end Sharp.UniformTail.Multi247
