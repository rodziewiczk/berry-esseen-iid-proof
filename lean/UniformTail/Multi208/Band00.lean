module

public import UniformTail.Multi208.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band00

@[expose] public section
namespace Sharp.UniformTail.Multi208
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths00 : List (List (Fin 6)) := []
private theorem checked00 : pathChecks 208 problemAt (stripRows Windows.band00 208) paths00 := by decide +kernel
theorem rows00 : ∀ a ∈ stripRows Windows.band00 208, NoisyRowExcluded 208 a :=
  excluded_by_paths (@hulls_checked) checked00

end Sharp.UniformTail.Multi208
