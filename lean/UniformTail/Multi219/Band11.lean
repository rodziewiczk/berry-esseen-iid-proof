module

public import UniformTail.Multi219.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band11

@[expose] public section
namespace Sharp.UniformTail.Multi219
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths11 : List (List (Fin 10)) := [[0,2,9],
[0,2,9],
[0,2,9],
[0,2,9],
[0,2,9],
[0,2,9],
[0,2,9],
[0,2,9],
[0,2,9],
[0,2,9],
[0,2,9],
[0,2,9],
[0,2,9],
[0,2,9],
[0,3,9],
[0,2,9],
[0,2,9],
[0,2,9],
[0,2,9],
[0,2,9],
[0,2,9],
[0,3,9],
[0,3,9],
[0,3,9],
[0,2,9],
[0,2,9],
[0,2,9],
[0,2,9],
[0,3,9],
[0,3,9],
[0,3,9],
[0,3,9],
[0,3,9],
[0,3,9],
[0,5,9],
[0,5,9],
[0,5,9],
[0,5,9],
[0,5,9],
[0,5,9],
[0,5,9],
[0,5,9],
[0,5,9],
[0,5,9],
[0,5,9],
[0,7,9]]
private theorem checked11 : pathChecks 219 problemAt (stripRows Windows.band11 219) paths11 := by decide +kernel
theorem rows11 : ∀ a ∈ stripRows Windows.band11 219, NoisyRowExcluded 219 a :=
  excluded_by_paths (@hulls_checked) checked11

end Sharp.UniformTail.Multi219
