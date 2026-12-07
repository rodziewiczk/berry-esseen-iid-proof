module

public import UniformTail.Multi243.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band05

@[expose] public section
namespace Sharp.UniformTail.Multi243
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths05 : List (List (Fin 7)) := []
private theorem checked05 : pathChecks 243 problemAt (stripRows Windows.band05 243) paths05 := by decide +kernel
theorem rows05 : ∀ a ∈ stripRows Windows.band05 243, NoisyRowExcluded 243 a :=
  excluded_by_paths (@hulls_checked) checked05

end Sharp.UniformTail.Multi243
