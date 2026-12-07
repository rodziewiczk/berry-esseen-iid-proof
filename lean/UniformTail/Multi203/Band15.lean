module

public import UniformTail.Multi203.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band15

@[expose] public section
namespace Sharp.UniformTail.Multi203
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths15 : List (List (Fin 3)) := []
private theorem checked15 : pathChecks 203 problemAt (stripRows Windows.band15 203) paths15 := by decide +kernel
theorem rows15 : ∀ a ∈ stripRows Windows.band15 203, NoisyRowExcluded 203 a :=
  excluded_by_paths (@hulls_checked) checked15

end Sharp.UniformTail.Multi203
