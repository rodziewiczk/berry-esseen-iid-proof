module

public import UniformTail.Multi242.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band00

@[expose] public section
namespace Sharp.UniformTail.Multi242
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths00 : List (List (Fin 7)) := []
private theorem checked00 : pathChecks 242 problemAt (stripRows Windows.band00 242) paths00 := by decide +kernel
theorem rows00 : ∀ a ∈ stripRows Windows.band00 242, NoisyRowExcluded 242 a :=
  excluded_by_paths (@hulls_checked) checked00

end Sharp.UniformTail.Multi242
