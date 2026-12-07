module

public import UniformTail.Multi234.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band00

@[expose] public section
namespace Sharp.UniformTail.Multi234
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths00 : List (List (Fin 7)) := []
private theorem checked00 : pathChecks 234 problemAt (stripRows Windows.band00 234) paths00 := by decide +kernel
theorem rows00 : ∀ a ∈ stripRows Windows.band00 234, NoisyRowExcluded 234 a :=
  excluded_by_paths (@hulls_checked) checked00

end Sharp.UniformTail.Multi234
