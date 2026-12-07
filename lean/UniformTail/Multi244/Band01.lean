module

public import UniformTail.Multi244.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band01

@[expose] public section
namespace Sharp.UniformTail.Multi244
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths01 : List (List (Fin 7)) := []
private theorem checked01 : pathChecks 244 problemAt (stripRows Windows.band01 244) paths01 := by decide +kernel
theorem rows01 : ∀ a ∈ stripRows Windows.band01 244, NoisyRowExcluded 244 a :=
  excluded_by_paths (@hulls_checked) checked01

end Sharp.UniformTail.Multi244
