module

public import UniformTail.Multi249.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band20

@[expose] public section
namespace Sharp.UniformTail.Multi249
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths20 : List (List (Fin 5)) := []
private theorem checked20 : pathChecks 249 problemAt (stripRows Windows.band20 249) paths20 := by decide +kernel
theorem rows20 : ∀ a ∈ stripRows Windows.band20 249, NoisyRowExcluded 249 a :=
  excluded_by_paths (@hulls_checked) checked20

end Sharp.UniformTail.Multi249
