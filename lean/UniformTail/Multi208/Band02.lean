module

public import UniformTail.Multi208.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band02

@[expose] public section
namespace Sharp.UniformTail.Multi208
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths02 : List (List (Fin 6)) := []
private theorem checked02 : pathChecks 208 problemAt (stripRows Windows.band02 208) paths02 := by decide +kernel
theorem rows02 : ∀ a ∈ stripRows Windows.band02 208, NoisyRowExcluded 208 a :=
  excluded_by_paths (@hulls_checked) checked02

end Sharp.UniformTail.Multi208
