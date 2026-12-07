module

public import UniformTail.Multi220.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band05

@[expose] public section
namespace Sharp.UniformTail.Multi220
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths05 : List (List (Fin 12)) := []
private theorem checked05 : pathChecks 220 problemAt (stripRows Windows.band05 220) paths05 := by decide +kernel
theorem rows05 : ∀ a ∈ stripRows Windows.band05 220, NoisyRowExcluded 220 a :=
  excluded_by_paths (@hulls_checked) checked05

end Sharp.UniformTail.Multi220
