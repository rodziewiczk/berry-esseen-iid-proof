module

public import UniformTail.Multi211.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band01

@[expose] public section
namespace Sharp.UniformTail.Multi211
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths01 : List (List (Fin 14)) := []
private theorem checked01 : pathChecks 211 problemAt (stripRows Windows.band01 211) paths01 := by decide +kernel
theorem rows01 : ∀ a ∈ stripRows Windows.band01 211, NoisyRowExcluded 211 a :=
  excluded_by_paths (@hulls_checked) checked01

end Sharp.UniformTail.Multi211
