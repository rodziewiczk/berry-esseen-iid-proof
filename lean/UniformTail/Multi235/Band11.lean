module

public import UniformTail.Multi235.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band11

@[expose] public section
namespace Sharp.UniformTail.Multi235
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths11 : List (List (Fin 7)) := [[0,2,6],
[0,2,6],
[0,2,6],
[0,3,6],
[0,2,6],
[0,2,6],
[0,2,6],
[0,2,6],
[0,2,6],
[0,2,6],
[0,2,6],
[0,3,6],
[0,3,6],
[0,2,6],
[0,2,6],
[0,2,6],
[0,2,6],
[0,2,6],
[0,2,6],
[0,2,6],
[0,3,6],
[0,3,6],
[0,3,6],
[0,3,6],
[0,2,6],
[0,2,6],
[0,2,6],
[0,2,6],
[0,2,6],
[0,2,6],
[0,3,6],
[0,3,6],
[0,3,6],
[0,3,6],
[0,3,6],
[0,3,6],
[0,2,6],
[0,2,6],
[0,2,6],
[0,2,6],
[0,4,6],
[0,4,6],
[0,4,6],
[0,4,6],
[0,4,6],
[0,4,6],
[0,4,6],
[0,4,6],
[0,4,6],
[0,4,6],
[0,4,6],
[0,4,6],
[0,4,6],
[0,4,6],
[0,4,6],
[0,4,6],
[0,4,6],
[0,4,6],
[0,4,6],
[0,4,6],
[0,4,6],
[0,4,6],
[0,4,6]]
private theorem checked11 : pathChecks 235 problemAt (stripRows Windows.band11 235) paths11 := by decide +kernel
theorem rows11 : ∀ a ∈ stripRows Windows.band11 235, NoisyRowExcluded 235 a :=
  excluded_by_paths (@hulls_checked) checked11

end Sharp.UniformTail.Multi235
