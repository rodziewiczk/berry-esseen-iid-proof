module

public import UniformTail.Multi213.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band04

@[expose] public section
namespace Sharp.UniformTail.Multi213
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths04 : List (List (Fin 19)) := []
private theorem checked04 : pathChecks 213 problemAt (stripRows Windows.band04 213) paths04 := by decide +kernel
theorem rows04 : ∀ a ∈ stripRows Windows.band04 213, NoisyRowExcluded 213 a :=
  excluded_by_paths (@hulls_checked) checked04

end Sharp.UniformTail.Multi213
