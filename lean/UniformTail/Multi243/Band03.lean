module

public import UniformTail.Multi243.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band03

@[expose] public section
namespace Sharp.UniformTail.Multi243
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths03 : List (List (Fin 7)) := []
private theorem checked03 : pathChecks 243 problemAt (stripRows Windows.band03 243) paths03 := by decide +kernel
theorem rows03 : ∀ a ∈ stripRows Windows.band03 243, NoisyRowExcluded 243 a :=
  excluded_by_paths (@hulls_checked) checked03

end Sharp.UniformTail.Multi243
