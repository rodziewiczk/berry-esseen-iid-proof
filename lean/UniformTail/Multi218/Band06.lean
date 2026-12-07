module

public import UniformTail.Multi218.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band06

@[expose] public section
namespace Sharp.UniformTail.Multi218
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths06 : List (List (Fin 8)) := []
private theorem checked06 : pathChecks 218 problemAt (stripRows Windows.band06 218) paths06 := by decide +kernel
theorem rows06 : ∀ a ∈ stripRows Windows.band06 218, NoisyRowExcluded 218 a :=
  excluded_by_paths (@hulls_checked) checked06

end Sharp.UniformTail.Multi218
