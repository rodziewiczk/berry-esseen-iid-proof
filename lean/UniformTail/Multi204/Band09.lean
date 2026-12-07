module

public import UniformTail.Multi204.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band09

@[expose] public section
namespace Sharp.UniformTail.Multi204
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths09 : List (List (Fin 3)) := []
private theorem checked09 : pathChecks 204 problemAt (stripRows Windows.band09 204) paths09 := by decide +kernel
theorem rows09 : ∀ a ∈ stripRows Windows.band09 204, NoisyRowExcluded 204 a :=
  excluded_by_paths (@hulls_checked) checked09

end Sharp.UniformTail.Multi204
