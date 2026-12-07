module

public import UniformTail.Multi222.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band05

@[expose] public section
namespace Sharp.UniformTail.Multi222
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths05 : List (List (Fin 8)) := []
private theorem checked05 : pathChecks 222 problemAt (stripRows Windows.band05 222) paths05 := by decide +kernel
theorem rows05 : ∀ a ∈ stripRows Windows.band05 222, NoisyRowExcluded 222 a :=
  excluded_by_paths (@hulls_checked) checked05

end Sharp.UniformTail.Multi222
