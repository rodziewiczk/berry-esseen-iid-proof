module

public import UniformTail.Multi219.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band00

@[expose] public section
namespace Sharp.UniformTail.Multi219
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths00 : List (List (Fin 10)) := []
private theorem checked00 : pathChecks 219 problemAt (stripRows Windows.band00 219) paths00 := by decide +kernel
theorem rows00 : ∀ a ∈ stripRows Windows.band00 219, NoisyRowExcluded 219 a :=
  excluded_by_paths (@hulls_checked) checked00

end Sharp.UniformTail.Multi219
