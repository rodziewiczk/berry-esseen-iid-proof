module

public import UniformTail.Multi255.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band04

@[expose] public section
namespace Sharp.UniformTail.Multi255
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths04 : List (List (Fin 4)) := []
private theorem checked04 : pathChecks 255 problemAt (stripRows Windows.band04 255) paths04 := by decide +kernel
theorem rows04 : ∀ a ∈ stripRows Windows.band04 255, NoisyRowExcluded 255 a :=
  excluded_by_paths (@hulls_checked) checked04

end Sharp.UniformTail.Multi255
