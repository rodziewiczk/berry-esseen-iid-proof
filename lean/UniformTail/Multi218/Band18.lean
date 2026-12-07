module

public import UniformTail.Multi218.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band18

@[expose] public section
namespace Sharp.UniformTail.Multi218
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths18 : List (List (Fin 8)) := []
private theorem checked18 : pathChecks 218 problemAt (stripRows Windows.band18 218) paths18 := by decide +kernel
theorem rows18 : ∀ a ∈ stripRows Windows.band18 218, NoisyRowExcluded 218 a :=
  excluded_by_paths (@hulls_checked) checked18

end Sharp.UniformTail.Multi218
