module

public import UniformTail.Multi221.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band02

@[expose] public section
namespace Sharp.UniformTail.Multi221
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths02 : List (List (Fin 10)) := []
private theorem checked02 : pathChecks 221 problemAt (stripRows Windows.band02 221) paths02 := by decide +kernel
theorem rows02 : ∀ a ∈ stripRows Windows.band02 221, NoisyRowExcluded 221 a :=
  excluded_by_paths (@hulls_checked) checked02

end Sharp.UniformTail.Multi221
