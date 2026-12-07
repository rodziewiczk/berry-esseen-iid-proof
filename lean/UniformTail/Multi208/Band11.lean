module

public import UniformTail.Multi208.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band11

@[expose] public section
namespace Sharp.UniformTail.Multi208
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths11 : List (List (Fin 6)) := [[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,3,5],
[0,3,5],
[0,3,5],
[0,3,5],
[0,3,5],
[0,3,5],
[0,3,5]]
private theorem checked11 : pathChecks 208 problemAt (stripRows Windows.band11 208) paths11 := by decide +kernel
theorem rows11 : ∀ a ∈ stripRows Windows.band11 208, NoisyRowExcluded 208 a :=
  excluded_by_paths (@hulls_checked) checked11

end Sharp.UniformTail.Multi208
