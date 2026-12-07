module

public import UniformTail.Multi203.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band08

@[expose] public section
namespace Sharp.UniformTail.Multi203
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths08 : List (List (Fin 3)) := []
private theorem checked08 : pathChecks 203 problemAt (stripRows Windows.band08 203) paths08 := by decide +kernel
theorem rows08 : ∀ a ∈ stripRows Windows.band08 203, NoisyRowExcluded 203 a :=
  excluded_by_paths (@hulls_checked) checked08

end Sharp.UniformTail.Multi203
