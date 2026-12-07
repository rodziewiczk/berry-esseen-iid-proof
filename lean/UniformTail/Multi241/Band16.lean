module

public import UniformTail.Multi241.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band16

@[expose] public section
namespace Sharp.UniformTail.Multi241
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths16 : List (List (Fin 7)) := []
private theorem checked16 : pathChecks 241 problemAt (stripRows Windows.band16 241) paths16 := by decide +kernel
theorem rows16 : ∀ a ∈ stripRows Windows.band16 241, NoisyRowExcluded 241 a :=
  excluded_by_paths (@hulls_checked) checked16

end Sharp.UniformTail.Multi241
