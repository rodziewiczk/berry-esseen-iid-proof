module

public import UniformTail.Multi227.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band05

@[expose] public section
namespace Sharp.UniformTail.Multi227
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths05 : List (List (Fin 8)) := []
private theorem checked05 : pathChecks 227 problemAt (stripRows Windows.band05 227) paths05 := by decide +kernel
theorem rows05 : ∀ a ∈ stripRows Windows.band05 227, NoisyRowExcluded 227 a :=
  excluded_by_paths (@hulls_checked) checked05

end Sharp.UniformTail.Multi227
