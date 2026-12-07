module

public import UniformTail.Multi213.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band12

@[expose] public section
namespace Sharp.UniformTail.Multi213
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths12 : List (List (Fin 19)) := [[0,16,14,18],
[0,16,14,18],
[0,16,14,18],
[0,16,14,18],
[0,16,14,18],
[0,16,14,18],
[0,16,14,18],
[0,16,14,18],
[0,16,14,18],
[0,16,14,18],
[0,16,14,18],
[0,16,14,18],
[0,16,14,18],
[0,5,14,18],
[0,5,14,18],
[0,15,14,18],
[0,17,1,14,18],
[0,17,1,14,18],
[0,2,3,4,14,18],
[0,2,3,4,14,18],
[0,5,14,18],
[0,5,14,18],
[0,5,14,18],
[0,5,14,18],
[0,17,1,14,18],
[0,2,3,4,14,18],
[0,2,3,4,14,18],
[0,5,14,18],
[0,5,14,18],
[0,5,14,18],
[0,5,14,18],
[0,5,14,18],
[0,5,14,18],
[0,5,14,18],
[0,6,14,18],
[0,6,14,18],
[0,6,14,18],
[0,6,14,18],
[0,6,14,18],
[0,7,8,9,14,18],
[0,7,8,9,14,18],
[0,10,11,12,14,18],
[0,10,11,12,14,18],
[0,10,11,12,14,18],
[0,10,11,12,14,18],
[0,10,11,12,14,18]]
private theorem checked12 : pathChecks 213 problemAt (stripRows Windows.band12 213) paths12 := by decide +kernel
theorem rows12 : ∀ a ∈ stripRows Windows.band12 213, NoisyRowExcluded 213 a :=
  excluded_by_paths (@hulls_checked) checked12

end Sharp.UniformTail.Multi213
