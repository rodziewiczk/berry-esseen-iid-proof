module

public import UniformTail.Multi228.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band12

@[expose] public section
namespace Sharp.UniformTail.Multi228
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths12 : List (List (Fin 8)) := [[0,2,7],
[0,2,7],
[0,2,7],
[0,4,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,4,7],
[0,4,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,4,7],
[0,4,7],
[0,4,7],
[0,4,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,4,7],
[0,4,7],
[0,4,7],
[0,4,7],
[0,4,7],
[0,4,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,5,7],
[0,5,7],
[0,5,7],
[0,5,7],
[0,5,7],
[0,5,7],
[0,6,7],
[0,6,7],
[0,6,7],
[0,6,7],
[0,5,7],
[0,5,7],
[0,5,7],
[0,5,7],
[0,6,7],
[0,6,7],
[0,6,7],
[0,6,7],
[0,6,7],
[0,6,7],
[0,6,7],
[0,6,7],
[0,6,7]]
private theorem checked12 : pathChecks 228 problemAt (stripRows Windows.band12 228) paths12 := by decide +kernel
theorem rows12 : ∀ a ∈ stripRows Windows.band12 228, NoisyRowExcluded 228 a :=
  excluded_by_paths (@hulls_checked) checked12

end Sharp.UniformTail.Multi228
