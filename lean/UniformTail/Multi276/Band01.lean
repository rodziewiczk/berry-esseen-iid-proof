module

public import UniformTail.Multi276.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band01

@[expose] public section
namespace Sharp.UniformTail.Multi276
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths01 : List (List (Fin 2)) := []
private theorem checked01 : pathChecks 276 problemAt (stripRows Windows.band01 276) paths01 := by decide +kernel
theorem rows01 : ∀ a ∈ stripRows Windows.band01 276, NoisyRowExcluded 276 a :=
  excluded_by_paths (@hulls_checked) checked01

end Sharp.UniformTail.Multi276
