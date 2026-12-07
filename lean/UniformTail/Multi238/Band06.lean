module

public import UniformTail.Multi238.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band06

@[expose] public section
namespace Sharp.UniformTail.Multi238
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths06 : List (List (Fin 7)) := []
private theorem checked06 : pathChecks 238 problemAt (stripRows Windows.band06 238) paths06 := by decide +kernel
theorem rows06 : ∀ a ∈ stripRows Windows.band06 238, NoisyRowExcluded 238 a :=
  excluded_by_paths (@hulls_checked) checked06

end Sharp.UniformTail.Multi238
