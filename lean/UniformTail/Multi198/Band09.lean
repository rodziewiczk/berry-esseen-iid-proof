module

public import UniformTail.Multi198.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band09

@[expose] public section
namespace Sharp.UniformTail.Multi198
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths09 : List (List (Fin 2)) := []
private theorem checked09 : pathChecks 198 problemAt (stripRows Windows.band09 198) paths09 := by decide +kernel
theorem rows09 : ∀ a ∈ stripRows Windows.band09 198, NoisyRowExcluded 198 a :=
  excluded_by_paths (@hulls_checked) checked09

end Sharp.UniformTail.Multi198
