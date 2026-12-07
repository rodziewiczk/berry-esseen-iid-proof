module

public import UniformTail.Multi236.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band13

@[expose] public section
namespace Sharp.UniformTail.Multi236
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths13 : List (List (Fin 7)) := [[0,2,5],
[0,6,5],
[0,6,5],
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
[0,6,5],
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
private theorem checked13 : pathChecks 236 problemAt (stripRows Windows.band13 236) paths13 := by decide +kernel
theorem rows13 : ∀ a ∈ stripRows Windows.band13 236, NoisyRowExcluded 236 a :=
  excluded_by_paths (@hulls_checked) checked13

end Sharp.UniformTail.Multi236
