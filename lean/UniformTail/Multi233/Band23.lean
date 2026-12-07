module

public import UniformTail.Multi233.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band23

@[expose] public section
namespace Sharp.UniformTail.Multi233
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths23 : List (List (Fin 7)) := []
private theorem checked23 : pathChecks 233 problemAt (stripRows Windows.band23 233) paths23 := by decide +kernel
theorem rows23 : ∀ a ∈ stripRows Windows.band23 233, NoisyRowExcluded 233 a :=
  excluded_by_paths (@hulls_checked) checked23

end Sharp.UniformTail.Multi233
