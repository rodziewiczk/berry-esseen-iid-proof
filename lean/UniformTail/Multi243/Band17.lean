module

public import UniformTail.Multi243.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band17

@[expose] public section
namespace Sharp.UniformTail.Multi243
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths17 : List (List (Fin 7)) := []
private theorem checked17 : pathChecks 243 problemAt (stripRows Windows.band17 243) paths17 := by decide +kernel
theorem rows17 : ∀ a ∈ stripRows Windows.band17 243, NoisyRowExcluded 243 a :=
  excluded_by_paths (@hulls_checked) checked17

end Sharp.UniformTail.Multi243
