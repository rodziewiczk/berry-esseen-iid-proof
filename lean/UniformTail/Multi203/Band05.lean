module

public import UniformTail.Multi203.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band05

@[expose] public section
namespace Sharp.UniformTail.Multi203
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths05 : List (List (Fin 3)) := []
private theorem checked05 : pathChecks 203 problemAt (stripRows Windows.band05 203) paths05 := by decide +kernel
theorem rows05 : ∀ a ∈ stripRows Windows.band05 203, NoisyRowExcluded 203 a :=
  excluded_by_paths (@hulls_checked) checked05

end Sharp.UniformTail.Multi203
