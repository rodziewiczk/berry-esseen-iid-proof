module

public import UniformTail.Multi227.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band14

@[expose] public section
namespace Sharp.UniformTail.Multi227
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths14 : List (List (Fin 8)) := [[0,4,7],
[0,4,7],
[0,2,7],
[0,2,7],
[0,4,7],
[0,4,7],
[0,4,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,4,7],
[0,4,7],
[0,4,7],
[0,4,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,4,7],
[0,4,7],
[0,4,7],
[0,4,7],
[0,4,7],
[0,4,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,2,7],
[0,6,7],
[0,6,7],
[0,6,7],
[0,4,7],
[0,4,7],
[0,4,7],
[0,4,7],
[0,6,7],
[0,2,7],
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
[0,6,7],
[0,6,7],
[0,6,7]]
private theorem checked14 : pathChecks 227 problemAt (stripRows Windows.band14 227) paths14 := by decide +kernel
theorem rows14 : ∀ a ∈ stripRows Windows.band14 227, NoisyRowExcluded 227 a :=
  excluded_by_paths (@hulls_checked) checked14

end Sharp.UniformTail.Multi227
