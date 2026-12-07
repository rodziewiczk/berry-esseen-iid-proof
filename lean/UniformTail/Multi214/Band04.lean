module

public import UniformTail.Multi214.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band04

@[expose] public section
namespace Sharp.UniformTail.Multi214
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths04 : List (List (Fin 18)) := []
private theorem checked04 : pathChecks 214 problemAt (stripRows Windows.band04 214) paths04 := by decide +kernel
theorem rows04 : ∀ a ∈ stripRows Windows.band04 214, NoisyRowExcluded 214 a :=
  excluded_by_paths (@hulls_checked) checked04

end Sharp.UniformTail.Multi214
