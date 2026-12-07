module

public import UniformTail.Multi207.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band09

@[expose] public section
namespace Sharp.UniformTail.Multi207
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths09 : List (List (Fin 6)) := []
private theorem checked09 : pathChecks 207 problemAt (stripRows Windows.band09 207) paths09 := by decide +kernel
theorem rows09 : ∀ a ∈ stripRows Windows.band09 207, NoisyRowExcluded 207 a :=
  excluded_by_paths (@hulls_checked) checked09

end Sharp.UniformTail.Multi207
