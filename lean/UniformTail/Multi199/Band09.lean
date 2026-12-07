module

public import UniformTail.Multi199.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band09

@[expose] public section
namespace Sharp.UniformTail.Multi199
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths09 : List (List (Fin 2)) := []
private theorem checked09 : pathChecks 199 problemAt (stripRows Windows.band09 199) paths09 := by decide +kernel
theorem rows09 : ∀ a ∈ stripRows Windows.band09 199, NoisyRowExcluded 199 a :=
  excluded_by_paths (@hulls_checked) checked09

end Sharp.UniformTail.Multi199
