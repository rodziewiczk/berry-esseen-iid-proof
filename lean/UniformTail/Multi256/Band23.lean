module

public import UniformTail.Multi256.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band23

@[expose] public section
namespace Sharp.UniformTail.Multi256
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths23 : List (List (Fin 4)) := []
private theorem checked23 : pathChecks 256 problemAt (stripRows Windows.band23 256) paths23 := by decide +kernel
theorem rows23 : ∀ a ∈ stripRows Windows.band23 256, NoisyRowExcluded 256 a :=
  excluded_by_paths (@hulls_checked) checked23

end Sharp.UniformTail.Multi256
