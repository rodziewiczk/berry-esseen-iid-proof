module

public import UniformTail.Multi220.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band12

@[expose] public section
namespace Sharp.UniformTail.Multi220
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths12 : List (List (Fin 12)) := [[0,10,9],
[0,10,9],
[0,10,9],
[0,10,9],
[0,10,9],
[0,10,9],
[0,10,9],
[0,10,9],
[0,4,9],
[0,10,9],
[0,10,9],
[0,10,9],
[0,10,9],
[0,10,9],
[0,10,9],
[0,10,9],
[0,4,9],
[0,4,9],
[0,4,9],
[0,11,9],
[0,11,9],
[0,11,9],
[0,11,9],
[0,2,3,9],
[0,2,3,9],
[0,4,9],
[0,4,9],
[0,4,9],
[0,4,9],
[0,4,9],
[0,11,9],
[0,2,3,9],
[0,2,3,9],
[0,4,9],
[0,4,9],
[0,4,9],
[0,4,9],
[0,4,9],
[0,4,9],
[0,4,9],
[0,4,9],
[0,7,9],
[0,6,9],
[0,6,9],
[0,6,9],
[0,6,9],
[0,6,9],
[0,6,9],
[0,6,9],
[0,6,9],
[0,6,9],
[0,7,9],
[0,7,9],
[0,7,9],
[0,7,9],
[0,7,9]]
private theorem checked12 : pathChecks 220 problemAt (stripRows Windows.band12 220) paths12 := by decide +kernel
theorem rows12 : ∀ a ∈ stripRows Windows.band12 220, NoisyRowExcluded 220 a :=
  excluded_by_paths (@hulls_checked) checked12

end Sharp.UniformTail.Multi220
