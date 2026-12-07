module

public import UniformTail.Multi204.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band17

@[expose] public section
namespace Sharp.UniformTail.Multi204
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths17 : List (List (Fin 3)) := []
private theorem checked17 : pathChecks 204 problemAt (stripRows Windows.band17 204) paths17 := by decide +kernel
theorem rows17 : ∀ a ∈ stripRows Windows.band17 204, NoisyRowExcluded 204 a :=
  excluded_by_paths (@hulls_checked) checked17

end Sharp.UniformTail.Multi204
