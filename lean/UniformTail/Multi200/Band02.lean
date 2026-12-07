module

public import UniformTail.Multi200.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band02

@[expose] public section
namespace Sharp.UniformTail.Multi200
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths02 : List (List (Fin 2)) := []
private theorem checked02 : pathChecks 200 problemAt (stripRows Windows.band02 200) paths02 := by decide +kernel
theorem rows02 : ∀ a ∈ stripRows Windows.band02 200, NoisyRowExcluded 200 a :=
  excluded_by_paths (@hulls_checked) checked02

end Sharp.UniformTail.Multi200
