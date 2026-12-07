module

public import UniformTail.Multi219.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band17

@[expose] public section
namespace Sharp.UniformTail.Multi219
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths17 : List (List (Fin 10)) := []
private theorem checked17 : pathChecks 219 problemAt (stripRows Windows.band17 219) paths17 := by decide +kernel
theorem rows17 : ∀ a ∈ stripRows Windows.band17 219, NoisyRowExcluded 219 a :=
  excluded_by_paths (@hulls_checked) checked17

end Sharp.UniformTail.Multi219
