module

public import UniformTail.Multi211.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band07

@[expose] public section
namespace Sharp.UniformTail.Multi211
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths07 : List (List (Fin 14)) := []
private theorem checked07 : pathChecks 211 problemAt (stripRows Windows.band07 211) paths07 := by decide +kernel
theorem rows07 : ∀ a ∈ stripRows Windows.band07 211, NoisyRowExcluded 211 a :=
  excluded_by_paths (@hulls_checked) checked07

end Sharp.UniformTail.Multi211
