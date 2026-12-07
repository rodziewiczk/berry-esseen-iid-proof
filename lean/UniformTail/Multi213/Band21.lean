module

public import UniformTail.Multi213.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band21

@[expose] public section
namespace Sharp.UniformTail.Multi213
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths21 : List (List (Fin 19)) := []
private theorem checked21 : pathChecks 213 problemAt (stripRows Windows.band21 213) paths21 := by decide +kernel
theorem rows21 : ∀ a ∈ stripRows Windows.band21 213, NoisyRowExcluded 213 a :=
  excluded_by_paths (@hulls_checked) checked21

end Sharp.UniformTail.Multi213
