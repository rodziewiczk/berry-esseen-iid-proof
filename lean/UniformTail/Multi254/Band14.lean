module

public import UniformTail.Multi254.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band14

@[expose] public section
namespace Sharp.UniformTail.Multi254
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths14 : List (List (Fin 4)) := [[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2]]
private theorem checked14 : pathChecks 254 problemAt (stripRows Windows.band14 254) paths14 := by decide +kernel
theorem rows14 : ∀ a ∈ stripRows Windows.band14 254, NoisyRowExcluded 254 a :=
  excluded_by_paths (@hulls_checked) checked14

end Sharp.UniformTail.Multi254
