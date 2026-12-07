module

public import UniformTail.Multi227.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band17

@[expose] public section
namespace Sharp.UniformTail.Multi227
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths17 : List (List (Fin 8)) := []
private theorem checked17 : pathChecks 227 problemAt (stripRows Windows.band17 227) paths17 := by decide +kernel
theorem rows17 : ∀ a ∈ stripRows Windows.band17 227, NoisyRowExcluded 227 a :=
  excluded_by_paths (@hulls_checked) checked17

end Sharp.UniformTail.Multi227
