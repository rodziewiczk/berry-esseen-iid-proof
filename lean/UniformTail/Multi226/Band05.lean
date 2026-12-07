module

public import UniformTail.Multi226.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band05

@[expose] public section
namespace Sharp.UniformTail.Multi226
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths05 : List (List (Fin 8)) := []
private theorem checked05 : pathChecks 226 problemAt (stripRows Windows.band05 226) paths05 := by decide +kernel
theorem rows05 : ∀ a ∈ stripRows Windows.band05 226, NoisyRowExcluded 226 a :=
  excluded_by_paths (@hulls_checked) checked05

end Sharp.UniformTail.Multi226
