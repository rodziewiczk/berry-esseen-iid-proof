module

public import UniformTail.Multi219.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band07

@[expose] public section
namespace Sharp.UniformTail.Multi219
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths07 : List (List (Fin 10)) := []
private theorem checked07 : pathChecks 219 problemAt (stripRows Windows.band07 219) paths07 := by decide +kernel
theorem rows07 : ∀ a ∈ stripRows Windows.band07 219, NoisyRowExcluded 219 a :=
  excluded_by_paths (@hulls_checked) checked07

end Sharp.UniformTail.Multi219
