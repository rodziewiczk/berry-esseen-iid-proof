module

public import UniformTail.Multi200.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band05

@[expose] public section
namespace Sharp.UniformTail.Multi200
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths05 : List (List (Fin 2)) := []
private theorem checked05 : pathChecks 200 problemAt (stripRows Windows.band05 200) paths05 := by decide +kernel
theorem rows05 : ∀ a ∈ stripRows Windows.band05 200, NoisyRowExcluded 200 a :=
  excluded_by_paths (@hulls_checked) checked05

end Sharp.UniformTail.Multi200
