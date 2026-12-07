module

public import UniformTail.Multi261.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band01

@[expose] public section
namespace Sharp.UniformTail.Multi261
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths01 : List (List (Fin 3)) := []
private theorem checked01 : pathChecks 261 problemAt (stripRows Windows.band01 261) paths01 := by decide +kernel
theorem rows01 : ∀ a ∈ stripRows Windows.band01 261, NoisyRowExcluded 261 a :=
  excluded_by_paths (@hulls_checked) checked01

end Sharp.UniformTail.Multi261
