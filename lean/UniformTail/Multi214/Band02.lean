module

public import UniformTail.Multi214.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band02

@[expose] public section
namespace Sharp.UniformTail.Multi214
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths02 : List (List (Fin 18)) := []
private theorem checked02 : pathChecks 214 problemAt (stripRows Windows.band02 214) paths02 := by decide +kernel
theorem rows02 : ∀ a ∈ stripRows Windows.band02 214, NoisyRowExcluded 214 a :=
  excluded_by_paths (@hulls_checked) checked02

end Sharp.UniformTail.Multi214
