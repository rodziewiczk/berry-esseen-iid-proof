module

public import UniformTail.Multi211.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band03

@[expose] public section
namespace Sharp.UniformTail.Multi211
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths03 : List (List (Fin 14)) := []
private theorem checked03 : pathChecks 211 problemAt (stripRows Windows.band03 211) paths03 := by decide +kernel
theorem rows03 : ∀ a ∈ stripRows Windows.band03 211, NoisyRowExcluded 211 a :=
  excluded_by_paths (@hulls_checked) checked03

end Sharp.UniformTail.Multi211
