module

public import UniformTail.Multi264.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band18

@[expose] public section
namespace Sharp.UniformTail.Multi264
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths18 : List (List (Fin 3)) := []
private theorem checked18 : pathChecks 264 problemAt (stripRows Windows.band18 264) paths18 := by decide +kernel
theorem rows18 : ∀ a ∈ stripRows Windows.band18 264, NoisyRowExcluded 264 a :=
  excluded_by_paths (@hulls_checked) checked18

end Sharp.UniformTail.Multi264
