module

public import UniformTail.Multi200.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band06

@[expose] public section
namespace Sharp.UniformTail.Multi200
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths06 : List (List (Fin 2)) := []
private theorem checked06 : pathChecks 200 problemAt (stripRows Windows.band06 200) paths06 := by decide +kernel
theorem rows06 : ∀ a ∈ stripRows Windows.band06 200, NoisyRowExcluded 200 a :=
  excluded_by_paths (@hulls_checked) checked06

end Sharp.UniformTail.Multi200
