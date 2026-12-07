module

public import UniformTail.Multi214.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band06

@[expose] public section
namespace Sharp.UniformTail.Multi214
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths06 : List (List (Fin 18)) := []
private theorem checked06 : pathChecks 214 problemAt (stripRows Windows.band06 214) paths06 := by decide +kernel
theorem rows06 : ∀ a ∈ stripRows Windows.band06 214, NoisyRowExcluded 214 a :=
  excluded_by_paths (@hulls_checked) checked06

end Sharp.UniformTail.Multi214
