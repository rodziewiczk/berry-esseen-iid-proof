module

public import UniformTail.Multi206.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band07

@[expose] public section
namespace Sharp.UniformTail.Multi206
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths07 : List (List (Fin 5)) := []
private theorem checked07 : pathChecks 206 problemAt (stripRows Windows.band07 206) paths07 := by decide +kernel
theorem rows07 : ∀ a ∈ stripRows Windows.band07 206, NoisyRowExcluded 206 a :=
  excluded_by_paths (@hulls_checked) checked07

end Sharp.UniformTail.Multi206
