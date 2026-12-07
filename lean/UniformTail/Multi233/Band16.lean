module

public import UniformTail.Multi233.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band16

@[expose] public section
namespace Sharp.UniformTail.Multi233
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths16 : List (List (Fin 7)) := []
private theorem checked16 : pathChecks 233 problemAt (stripRows Windows.band16 233) paths16 := by decide +kernel
theorem rows16 : ∀ a ∈ stripRows Windows.band16 233, NoisyRowExcluded 233 a :=
  excluded_by_paths (@hulls_checked) checked16

end Sharp.UniformTail.Multi233
