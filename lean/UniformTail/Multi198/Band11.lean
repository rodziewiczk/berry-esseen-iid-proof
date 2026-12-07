module

public import UniformTail.Multi198.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band11

@[expose] public section
namespace Sharp.UniformTail.Multi198
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths11 : List (List (Fin 2)) := [[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1]]
private theorem checked11 : pathChecks 198 problemAt (stripRows Windows.band11 198) paths11 := by decide +kernel
theorem rows11 : ∀ a ∈ stripRows Windows.band11 198, NoisyRowExcluded 198 a :=
  excluded_by_paths (@hulls_checked) checked11

end Sharp.UniformTail.Multi198
