module

public import UniformTail.Multi260.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band22

@[expose] public section
namespace Sharp.UniformTail.Multi260
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths22 : List (List (Fin 3)) := []
private theorem checked22 : pathChecks 260 problemAt (stripRows Windows.band22 260) paths22 := by decide +kernel
theorem rows22 : ∀ a ∈ stripRows Windows.band22 260, NoisyRowExcluded 260 a :=
  excluded_by_paths (@hulls_checked) checked22

end Sharp.UniformTail.Multi260
