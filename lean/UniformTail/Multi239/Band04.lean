module

public import UniformTail.Multi239.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band04

@[expose] public section
namespace Sharp.UniformTail.Multi239
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths04 : List (List (Fin 7)) := []
private theorem checked04 : pathChecks 239 problemAt (stripRows Windows.band04 239) paths04 := by decide +kernel
theorem rows04 : ∀ a ∈ stripRows Windows.band04 239, NoisyRowExcluded 239 a :=
  excluded_by_paths (@hulls_checked) checked04

end Sharp.UniformTail.Multi239
