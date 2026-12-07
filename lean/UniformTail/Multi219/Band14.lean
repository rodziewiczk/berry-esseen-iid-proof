module

public import UniformTail.Multi219.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band14

@[expose] public section
namespace Sharp.UniformTail.Multi219
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths14 : List (List (Fin 10)) := [[0,2,9],
[0,2,9],
[0,2,9],
[0,4,9],
[0,4,9],
[0,2,9],
[0,2,9],
[0,2,9],
[0,2,9],
[0,4,9],
[0,4,9],
[0,4,9],
[0,2,9],
[0,2,9],
[0,2,9],
[0,2,9],
[0,2,9],
[0,2,9],
[0,4,9],
[0,4,9],
[0,4,9],
[0,4,9],
[0,4,9],
[0,2,9],
[0,2,9],
[0,2,9],
[0,2,9],
[0,2,9],
[0,2,9],
[0,4,9],
[0,4,9],
[0,4,9],
[0,4,9],
[0,4,9],
[0,4,9],
[0,4,9],
[0,2,9],
[0,2,9],
[0,2,9],
[0,6,9],
[0,6,9],
[0,6,9],
[0,6,9],
[0,6,9],
[0,6,9],
[0,8,9],
[0,8,9],
[0,8,9],
[0,8,9],
[0,8,9],
[0,6,9],
[0,8,9],
[0,8,9],
[0,8,9],
[0,8,9],
[0,8,9],
[0,8,9],
[0,8,9],
[0,8,9],
[0,8,9],
[0,8,9],
[0,8,9],
[0,8,9]]
private theorem checked14 : pathChecks 219 problemAt (stripRows Windows.band14 219) paths14 := by decide +kernel
theorem rows14 : ∀ a ∈ stripRows Windows.band14 219, NoisyRowExcluded 219 a :=
  excluded_by_paths (@hulls_checked) checked14

end Sharp.UniformTail.Multi219
