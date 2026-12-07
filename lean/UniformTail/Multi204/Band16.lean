module

public import UniformTail.Multi204.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band16

@[expose] public section
namespace Sharp.UniformTail.Multi204
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths16 : List (List (Fin 3)) := []
private theorem checked16 : pathChecks 204 problemAt (stripRows Windows.band16 204) paths16 := by decide +kernel
theorem rows16 : ∀ a ∈ stripRows Windows.band16 204, NoisyRowExcluded 204 a :=
  excluded_by_paths (@hulls_checked) checked16

end Sharp.UniformTail.Multi204
