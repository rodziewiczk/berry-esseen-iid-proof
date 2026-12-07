module

public import UniformTail.Multi215.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band05

@[expose] public section
namespace Sharp.UniformTail.Multi215
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths05 : List (List (Fin 17)) := []
private theorem checked05 : pathChecks 215 problemAt (stripRows Windows.band05 215) paths05 := by decide +kernel
theorem rows05 : ∀ a ∈ stripRows Windows.band05 215, NoisyRowExcluded 215 a :=
  excluded_by_paths (@hulls_checked) checked05

end Sharp.UniformTail.Multi215
