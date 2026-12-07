module

public import UniformTail.Multi249.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band02

@[expose] public section
namespace Sharp.UniformTail.Multi249
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths02 : List (List (Fin 5)) := []
private theorem checked02 : pathChecks 249 problemAt (stripRows Windows.band02 249) paths02 := by decide +kernel
theorem rows02 : ∀ a ∈ stripRows Windows.band02 249, NoisyRowExcluded 249 a :=
  excluded_by_paths (@hulls_checked) checked02

end Sharp.UniformTail.Multi249
