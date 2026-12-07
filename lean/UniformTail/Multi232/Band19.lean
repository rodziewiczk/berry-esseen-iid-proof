module

public import UniformTail.Multi232.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band19

@[expose] public section
namespace Sharp.UniformTail.Multi232
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths19 : List (List (Fin 7)) := []
private theorem checked19 : pathChecks 232 problemAt (stripRows Windows.band19 232) paths19 := by decide +kernel
theorem rows19 : ∀ a ∈ stripRows Windows.band19 232, NoisyRowExcluded 232 a :=
  excluded_by_paths (@hulls_checked) checked19

end Sharp.UniformTail.Multi232
