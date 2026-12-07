module

public import UniformTail.Multi247.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band20

@[expose] public section
namespace Sharp.UniformTail.Multi247
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths20 : List (List (Fin 6)) := []
private theorem checked20 : pathChecks 247 problemAt (stripRows Windows.band20 247) paths20 := by decide +kernel
theorem rows20 : ∀ a ∈ stripRows Windows.band20 247, NoisyRowExcluded 247 a :=
  excluded_by_paths (@hulls_checked) checked20

end Sharp.UniformTail.Multi247
