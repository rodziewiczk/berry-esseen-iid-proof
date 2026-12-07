module

public import UniformTail.Multi210.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band15

@[expose] public section
namespace Sharp.UniformTail.Multi210
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths15 : List (List (Fin 11)) := []
private theorem checked15 : pathChecks 210 problemAt (stripRows Windows.band15 210) paths15 := by decide +kernel
theorem rows15 : ∀ a ∈ stripRows Windows.band15 210, NoisyRowExcluded 210 a :=
  excluded_by_paths (@hulls_checked) checked15

end Sharp.UniformTail.Multi210
