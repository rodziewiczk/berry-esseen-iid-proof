module

public import UniformTail.Multi210.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band21

@[expose] public section
namespace Sharp.UniformTail.Multi210
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths21 : List (List (Fin 11)) := []
private theorem checked21 : pathChecks 210 problemAt (stripRows Windows.band21 210) paths21 := by decide +kernel
theorem rows21 : ∀ a ∈ stripRows Windows.band21 210, NoisyRowExcluded 210 a :=
  excluded_by_paths (@hulls_checked) checked21

end Sharp.UniformTail.Multi210
