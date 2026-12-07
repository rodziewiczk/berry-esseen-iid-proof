module

public import UniformTail.Multi221.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band05

@[expose] public section
namespace Sharp.UniformTail.Multi221
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths05 : List (List (Fin 10)) := []
private theorem checked05 : pathChecks 221 problemAt (stripRows Windows.band05 221) paths05 := by decide +kernel
theorem rows05 : ∀ a ∈ stripRows Windows.band05 221, NoisyRowExcluded 221 a :=
  excluded_by_paths (@hulls_checked) checked05

end Sharp.UniformTail.Multi221
