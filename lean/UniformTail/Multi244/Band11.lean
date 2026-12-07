module

public import UniformTail.Multi244.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band11

@[expose] public section
namespace Sharp.UniformTail.Multi244
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths11 : List (List (Fin 7)) := [[0,2,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,6,5],
[0,6,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,2,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5]]
private theorem checked11 : pathChecks 244 problemAt (stripRows Windows.band11 244) paths11 := by decide +kernel
theorem rows11 : ∀ a ∈ stripRows Windows.band11 244, NoisyRowExcluded 244 a :=
  excluded_by_paths (@hulls_checked) checked11

end Sharp.UniformTail.Multi244
