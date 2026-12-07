module

public import UniformTail.Multi200.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band04

@[expose] public section
namespace Sharp.UniformTail.Multi200
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths04 : List (List (Fin 2)) := []
private theorem checked04 : pathChecks 200 problemAt (stripRows Windows.band04 200) paths04 := by decide +kernel
theorem rows04 : ∀ a ∈ stripRows Windows.band04 200, NoisyRowExcluded 200 a :=
  excluded_by_paths (@hulls_checked) checked04

end Sharp.UniformTail.Multi200
