module

public import UniformTail.Multi236.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band12

@[expose] public section
namespace Sharp.UniformTail.Multi236
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths12 : List (List (Fin 7)) := [[0,2,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,6,5],
[0,6,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,2,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5]]
private theorem checked12 : pathChecks 236 problemAt (stripRows Windows.band12 236) paths12 := by decide +kernel
theorem rows12 : ∀ a ∈ stripRows Windows.band12 236, NoisyRowExcluded 236 a :=
  excluded_by_paths (@hulls_checked) checked12

end Sharp.UniformTail.Multi236
