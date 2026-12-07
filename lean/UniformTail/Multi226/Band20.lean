module

public import UniformTail.Multi226.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band20

@[expose] public section
namespace Sharp.UniformTail.Multi226
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths20 : List (List (Fin 8)) := []
private theorem checked20 : pathChecks 226 problemAt (stripRows Windows.band20 226) paths20 := by decide +kernel
theorem rows20 : ∀ a ∈ stripRows Windows.band20 226, NoisyRowExcluded 226 a :=
  excluded_by_paths (@hulls_checked) checked20

end Sharp.UniformTail.Multi226
