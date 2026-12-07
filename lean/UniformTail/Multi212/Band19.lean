module

public import UniformTail.Multi212.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band19

@[expose] public section
namespace Sharp.UniformTail.Multi212
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths19 : List (List (Fin 14)) := []
private theorem checked19 : pathChecks 212 problemAt (stripRows Windows.band19 212) paths19 := by decide +kernel
theorem rows19 : ∀ a ∈ stripRows Windows.band19 212, NoisyRowExcluded 212 a :=
  excluded_by_paths (@hulls_checked) checked19

end Sharp.UniformTail.Multi212
