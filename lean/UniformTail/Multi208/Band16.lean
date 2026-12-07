module

public import UniformTail.Multi208.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band16

@[expose] public section
namespace Sharp.UniformTail.Multi208
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths16 : List (List (Fin 6)) := []
private theorem checked16 : pathChecks 208 problemAt (stripRows Windows.band16 208) paths16 := by decide +kernel
theorem rows16 : ∀ a ∈ stripRows Windows.band16 208, NoisyRowExcluded 208 a :=
  excluded_by_paths (@hulls_checked) checked16

end Sharp.UniformTail.Multi208
