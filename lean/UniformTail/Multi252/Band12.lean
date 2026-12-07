module

public import UniformTail.Multi252.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band12

@[expose] public section
namespace Sharp.UniformTail.Multi252
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths12 : List (List (Fin 4)) := [[0,1,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3]]
private theorem checked12 : pathChecks 252 problemAt (stripRows Windows.band12 252) paths12 := by decide +kernel
theorem rows12 : ∀ a ∈ stripRows Windows.band12 252, NoisyRowExcluded 252 a :=
  excluded_by_paths (@hulls_checked) checked12

end Sharp.UniformTail.Multi252
