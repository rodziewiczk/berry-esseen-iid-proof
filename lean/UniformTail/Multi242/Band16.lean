module

public import UniformTail.Multi242.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band16

@[expose] public section
namespace Sharp.UniformTail.Multi242
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths16 : List (List (Fin 7)) := []
private theorem checked16 : pathChecks 242 problemAt (stripRows Windows.band16 242) paths16 := by decide +kernel
theorem rows16 : ∀ a ∈ stripRows Windows.band16 242, NoisyRowExcluded 242 a :=
  excluded_by_paths (@hulls_checked) checked16

end Sharp.UniformTail.Multi242
