module

public import UniformTail.Multi246.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band05

@[expose] public section
namespace Sharp.UniformTail.Multi246
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths05 : List (List (Fin 6)) := []
private theorem checked05 : pathChecks 246 problemAt (stripRows Windows.band05 246) paths05 := by decide +kernel
theorem rows05 : ∀ a ∈ stripRows Windows.band05 246, NoisyRowExcluded 246 a :=
  excluded_by_paths (@hulls_checked) checked05

end Sharp.UniformTail.Multi246
