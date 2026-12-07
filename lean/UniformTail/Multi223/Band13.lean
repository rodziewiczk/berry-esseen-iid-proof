module

public import UniformTail.Multi223.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band13

@[expose] public section
namespace Sharp.UniformTail.Multi223
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths13 : List (List (Fin 8)) := [[0,2,7],
[0,2,7],
[0,3,7],
[0,3,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,3,7],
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
[0,2,7],
[0,3,7],
[0,3,7],
[0,3,7],
[0,3,7],
[0,3,7],
[0,3,7],
[0,3,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,5,7],
[0,5,7],
[0,5,7],
[0,5,7],
[0,5,7],
[0,6,7],
[0,6,7],
[0,6,7],
[0,6,7],
[0,6,7],
[0,5,7],
[0,5,7],
[0,6,7],
[0,6,7],
[0,6,7],
[0,6,7],
[0,6,7],
[0,6,7],
[0,6,7],
[0,6,7],
[0,6,7],
[0,6,7],
[0,6,7]]
private theorem checked13 : pathChecks 223 problemAt (stripRows Windows.band13 223) paths13 := by decide +kernel
theorem rows13 : ∀ a ∈ stripRows Windows.band13 223, NoisyRowExcluded 223 a :=
  excluded_by_paths (@hulls_checked) checked13

end Sharp.UniformTail.Multi223
