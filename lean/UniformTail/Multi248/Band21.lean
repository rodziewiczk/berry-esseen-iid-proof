module

public import UniformTail.Multi248.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band21

@[expose] public section
namespace Sharp.UniformTail.Multi248
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths21 : List (List (Fin 5)) := []
private theorem checked21 : pathChecks 248 problemAt (stripRows Windows.band21 248) paths21 := by decide +kernel
theorem rows21 : ∀ a ∈ stripRows Windows.band21 248, NoisyRowExcluded 248 a :=
  excluded_by_paths (@hulls_checked) checked21

end Sharp.UniformTail.Multi248
