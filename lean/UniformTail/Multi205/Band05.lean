module

public import UniformTail.Multi205.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band05

@[expose] public section
namespace Sharp.UniformTail.Multi205
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths05 : List (List (Fin 3)) := []
private theorem checked05 : pathChecks 205 problemAt (stripRows Windows.band05 205) paths05 := by decide +kernel
theorem rows05 : ∀ a ∈ stripRows Windows.band05 205, NoisyRowExcluded 205 a :=
  excluded_by_paths (@hulls_checked) checked05

end Sharp.UniformTail.Multi205
