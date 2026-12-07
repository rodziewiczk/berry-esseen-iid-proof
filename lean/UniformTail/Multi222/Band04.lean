module

public import UniformTail.Multi222.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band04

@[expose] public section
namespace Sharp.UniformTail.Multi222
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths04 : List (List (Fin 8)) := []
private theorem checked04 : pathChecks 222 problemAt (stripRows Windows.band04 222) paths04 := by decide +kernel
theorem rows04 : ∀ a ∈ stripRows Windows.band04 222, NoisyRowExcluded 222 a :=
  excluded_by_paths (@hulls_checked) checked04

end Sharp.UniformTail.Multi222
