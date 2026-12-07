module

public import UniformTail.Multi256.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band02

@[expose] public section
namespace Sharp.UniformTail.Multi256
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths02 : List (List (Fin 4)) := []
private theorem checked02 : pathChecks 256 problemAt (stripRows Windows.band02 256) paths02 := by decide +kernel
theorem rows02 : ∀ a ∈ stripRows Windows.band02 256, NoisyRowExcluded 256 a :=
  excluded_by_paths (@hulls_checked) checked02

end Sharp.UniformTail.Multi256
