module

public import UniformTail.Multi215.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band04

@[expose] public section
namespace Sharp.UniformTail.Multi215
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths04 : List (List (Fin 17)) := []
private theorem checked04 : pathChecks 215 problemAt (stripRows Windows.band04 215) paths04 := by decide +kernel
theorem rows04 : ∀ a ∈ stripRows Windows.band04 215, NoisyRowExcluded 215 a :=
  excluded_by_paths (@hulls_checked) checked04

end Sharp.UniformTail.Multi215
