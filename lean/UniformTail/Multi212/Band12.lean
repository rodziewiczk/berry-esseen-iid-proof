module

public import UniformTail.Multi212.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band12

@[expose] public section
namespace Sharp.UniformTail.Multi212
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths12 : List (List (Fin 14)) := [[0,12,10,13],
[0,12,10,13],
[0,12,10,13],
[0,12,10,13],
[0,12,10,13],
[0,12,10,13],
[0,12,10,13],
[0,12,10,13],
[0,12,10,13],
[0,12,10,13],
[0,12,10,13],
[0,12,10,13],
[0,12,10,13],
[0,3,10,13],
[0,3,10,13],
[0,11,10,13],
[0,11,10,13],
[0,1,10,13],
[0,1,10,13],
[0,1,10,13],
[0,3,10,13],
[0,3,10,13],
[0,3,10,13],
[0,3,10,13],
[0,1,10,13],
[0,1,10,13],
[0,1,10,13],
[0,3,10,13],
[0,3,10,13],
[0,3,10,13],
[0,3,10,13],
[0,3,10,13],
[0,3,10,13],
[0,3,10,13],
[0,4,10,13],
[0,4,10,13],
[0,4,10,13],
[0,4,10,13],
[0,4,10,13],
[0,4,10,13],
[0,4,10,13],
[0,6,7,8,10,13],
[0,6,7,8,10,13],
[0,6,7,8,10,13],
[0,6,7,8,10,13],
[0,6,7,8,10,13]]
private theorem checked12 : pathChecks 212 problemAt (stripRows Windows.band12 212) paths12 := by decide +kernel
theorem rows12 : ∀ a ∈ stripRows Windows.band12 212, NoisyRowExcluded 212 a :=
  excluded_by_paths (@hulls_checked) checked12

end Sharp.UniformTail.Multi212
