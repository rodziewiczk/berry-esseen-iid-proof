module

public import UniformTail.Multi227.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band11

@[expose] public section
namespace Sharp.UniformTail.Multi227
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths11 : List (List (Fin 8)) := [[0,2,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,3,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,3,7],
[0,3,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,3,7],
[0,3,7],
[0,3,7],
[0,3,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,3,7],
[0,3,7],
[0,3,7],
[0,3,7],
[0,3,7],
[0,3,7],
[0,3,7],
[0,3,7],
[0,5,7],
[0,5,7],
[0,5,7],
[0,5,7],
[0,5,7],
[0,5,7],
[0,5,7],
[0,5,7],
[0,5,7],
[0,5,7],
[0,5,7],
[0,5,7],
[0,5,7],
[0,5,7]]
private theorem checked11 : pathChecks 227 problemAt (stripRows Windows.band11 227) paths11 := by decide +kernel
theorem rows11 : ∀ a ∈ stripRows Windows.band11 227, NoisyRowExcluded 227 a :=
  excluded_by_paths (@hulls_checked) checked11

end Sharp.UniformTail.Multi227
