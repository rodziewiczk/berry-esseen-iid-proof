module

public import UniformTail.Multi210.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band02

@[expose] public section
namespace Sharp.UniformTail.Multi210
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths02 : List (List (Fin 11)) := []
private theorem checked02 : pathChecks 210 problemAt (stripRows Windows.band02 210) paths02 := by decide +kernel
theorem rows02 : ∀ a ∈ stripRows Windows.band02 210, NoisyRowExcluded 210 a :=
  excluded_by_paths (@hulls_checked) checked02

end Sharp.UniformTail.Multi210
