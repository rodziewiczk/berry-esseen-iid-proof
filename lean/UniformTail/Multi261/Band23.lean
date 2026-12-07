module

public import UniformTail.Multi261.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band23

@[expose] public section
namespace Sharp.UniformTail.Multi261
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths23 : List (List (Fin 3)) := []
private theorem checked23 : pathChecks 261 problemAt (stripRows Windows.band23 261) paths23 := by decide +kernel
theorem rows23 : ∀ a ∈ stripRows Windows.band23 261, NoisyRowExcluded 261 a :=
  excluded_by_paths (@hulls_checked) checked23

end Sharp.UniformTail.Multi261
