module

public import UniformTail.Multi246.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band04

@[expose] public section
namespace Sharp.UniformTail.Multi246
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths04 : List (List (Fin 6)) := []
private theorem checked04 : pathChecks 246 problemAt (stripRows Windows.band04 246) paths04 := by decide +kernel
theorem rows04 : ∀ a ∈ stripRows Windows.band04 246, NoisyRowExcluded 246 a :=
  excluded_by_paths (@hulls_checked) checked04

end Sharp.UniformTail.Multi246
