module

public import UniformTail.Multi203.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band21

@[expose] public section
namespace Sharp.UniformTail.Multi203
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths21 : List (List (Fin 3)) := []
private theorem checked21 : pathChecks 203 problemAt (stripRows Windows.band21 203) paths21 := by decide +kernel
theorem rows21 : ∀ a ∈ stripRows Windows.band21 203, NoisyRowExcluded 203 a :=
  excluded_by_paths (@hulls_checked) checked21

end Sharp.UniformTail.Multi203
