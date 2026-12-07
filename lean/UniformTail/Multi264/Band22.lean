module

public import UniformTail.Multi264.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band22

@[expose] public section
namespace Sharp.UniformTail.Multi264
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths22 : List (List (Fin 3)) := []
private theorem checked22 : pathChecks 264 problemAt (stripRows Windows.band22 264) paths22 := by decide +kernel
theorem rows22 : ∀ a ∈ stripRows Windows.band22 264, NoisyRowExcluded 264 a :=
  excluded_by_paths (@hulls_checked) checked22

end Sharp.UniformTail.Multi264
