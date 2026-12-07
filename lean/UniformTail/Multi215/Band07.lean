module

public import UniformTail.Multi215.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band07

@[expose] public section
namespace Sharp.UniformTail.Multi215
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths07 : List (List (Fin 17)) := []
private theorem checked07 : pathChecks 215 problemAt (stripRows Windows.band07 215) paths07 := by decide +kernel
theorem rows07 : ∀ a ∈ stripRows Windows.band07 215, NoisyRowExcluded 215 a :=
  excluded_by_paths (@hulls_checked) checked07

end Sharp.UniformTail.Multi215
