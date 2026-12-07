module

public import UniformTail.Multi219.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band13

@[expose] public section
namespace Sharp.UniformTail.Multi219
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths13 : List (List (Fin 10)) := [[0,2,9],
[0,2,9],
[0,2,9],
[0,4,9],
[0,2,9],
[0,2,9],
[0,2,9],
[0,2,9],
[0,2,9],
[0,4,9],
[0,4,9],
[0,2,9],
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
[0,2,9],
[0,2,9],
[0,2,9],
[0,4,9],
[0,6,9],
[0,6,9],
[0,6,9],
[0,6,9],
[0,6,9],
[0,7,9],
[0,7,9],
[0,7,9],
[0,7,9],
[0,6,9],
[0,6,9],
[0,6,9],
[0,6,9],
[0,6,9],
[0,7,9],
[0,8,9],
[0,8,9],
[0,8,9],
[0,8,9],
[0,8,9],
[0,8,9],
[0,8,9],
[0,8,9]]
private theorem checked13 : pathChecks 219 problemAt (stripRows Windows.band13 219) paths13 := by decide +kernel
theorem rows13 : ∀ a ∈ stripRows Windows.band13 219, NoisyRowExcluded 219 a :=
  excluded_by_paths (@hulls_checked) checked13

end Sharp.UniformTail.Multi219
