module

public import UniformTail.Multi242.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band01

@[expose] public section
namespace Sharp.UniformTail.Multi242
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths01 : List (List (Fin 7)) := []
private theorem checked01 : pathChecks 242 problemAt (stripRows Windows.band01 242) paths01 := by decide +kernel
theorem rows01 : ∀ a ∈ stripRows Windows.band01 242, NoisyRowExcluded 242 a :=
  excluded_by_paths (@hulls_checked) checked01

end Sharp.UniformTail.Multi242
