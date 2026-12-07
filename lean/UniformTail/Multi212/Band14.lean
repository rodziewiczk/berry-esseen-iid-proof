module

public import UniformTail.Multi212.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band14

@[expose] public section
namespace Sharp.UniformTail.Multi212
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths14 : List (List (Fin 14)) := [[0,12,10,13],
[0,12,10,13],
[0,3,10,13],
[0,12,10,13],
[0,12,10,13],
[0,12,10,13],
[0,12,10,13],
[0,12,10,13],
[0,3,10,13],
[0,3,10,13],
[0,12,10,13],
[0,12,10,13],
[0,12,10,13],
[0,2,10,13],
[0,2,10,13],
[0,2,10,13],
[0,2,10,13],
[0,3,10,13],
[0,3,10,13],
[0,3,10,13],
[0,3,10,13],
[0,2,10,13],
[0,2,10,13],
[0,2,10,13],
[0,2,10,13],
[0,2,10,13],
[0,3,10,13],
[0,3,10,13],
[0,3,10,13],
[0,3,10,13],
[0,3,10,13],
[0,3,10,13],
[0,2,10,13],
[0,2,10,13],
[0,2,10,13],
[0,5,10,13],
[0,5,10,13],
[0,5,10,13],
[0,5,10,13],
[0,5,10,13],
[0,6,7,8,10,13],
[0,6,7,8,10,13],
[0,9,10,13],
[0,9,10,13],
[0,9,10,13],
[0,5,10,13],
[0,5,10,13],
[0,5,10,13],
[0,6,7,8,10,13],
[0,6,7,8,10,13],
[0,6,7,8,10,13],
[0,9,10,13],
[0,9,10,13],
[0,9,10,13],
[0,9,10,13],
[0,9,10,13],
[0,9,10,13],
[0,9,10,13],
[0,9,10,13]]
private theorem checked14 : pathChecks 212 problemAt (stripRows Windows.band14 212) paths14 := by decide +kernel
theorem rows14 : ∀ a ∈ stripRows Windows.band14 212, NoisyRowExcluded 212 a :=
  excluded_by_paths (@hulls_checked) checked14

end Sharp.UniformTail.Multi212
