module

public import UniformTail.Multi228.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band07

@[expose] public section
namespace Sharp.UniformTail.Multi228
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths07 : List (List (Fin 8)) := [[0,1,7],
[0,1,7]]
private theorem checked07 : pathChecks 228 problemAt (stripRows Windows.band07 228) paths07 := by decide +kernel
theorem rows07 : ∀ a ∈ stripRows Windows.band07 228, NoisyRowExcluded 228 a :=
  excluded_by_paths (@hulls_checked) checked07

end Sharp.UniformTail.Multi228
