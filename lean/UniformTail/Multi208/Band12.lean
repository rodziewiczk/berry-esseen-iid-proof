module

public import UniformTail.Multi208.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band12

@[expose] public section
namespace Sharp.UniformTail.Multi208
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths12 : List (List (Fin 6)) := [[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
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
[0,3,5],
[0,3,5],
[0,3,5],
[0,3,5],
[0,3,5],
[0,3,5],
[0,3,5],
[0,4,5],
[0,4,5],
[0,4,5],
[0,4,5]]
private theorem checked12 : pathChecks 208 problemAt (stripRows Windows.band12 208) paths12 := by decide +kernel
theorem rows12 : ∀ a ∈ stripRows Windows.band12 208, NoisyRowExcluded 208 a :=
  excluded_by_paths (@hulls_checked) checked12

end Sharp.UniformTail.Multi208
