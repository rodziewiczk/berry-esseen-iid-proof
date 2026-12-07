module

public import UniformTail.Multi247.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band12

@[expose] public section
namespace Sharp.UniformTail.Multi247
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
[0,5,4]]
private theorem checked12 : pathChecks 247 problemAt (stripRows Windows.band12 247) paths12 := by decide +kernel
theorem rows12 : ∀ a ∈ stripRows Windows.band12 247, NoisyRowExcluded 247 a :=
  excluded_by_paths (@hulls_checked) checked12

end Sharp.UniformTail.Multi247
