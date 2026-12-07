module

public import UniformTail.Multi213.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band14

@[expose] public section
namespace Sharp.UniformTail.Multi213
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths14 : List (List (Fin 19)) := [[0,16,14,18],
[0,16,14,18],
[0,5,14,18],
[0,5,14,18],
[0,16,14,18],
[0,16,14,18],
[0,16,14,18],
[0,16,14,18],
[0,5,14,18],
[0,5,14,18],
[0,5,14,18],
[0,16,14,18],
[0,16,14,18],
[0,16,14,18],
[0,16,14,18],
[0,17,1,14,18],
[0,17,1,14,18],
[0,2,3,4,14,18],
[0,5,14,18],
[0,5,14,18],
[0,5,14,18],
[0,5,14,18],
[0,17,1,14,18],
[0,17,1,14,18],
[0,17,1,14,18],
[0,17,1,14,18],
[0,2,3,4,14,18],
[0,2,3,4,14,18],
[0,5,14,18],
[0,5,14,18],
[0,5,14,18],
[0,5,14,18],
[0,5,14,18],
[0,5,14,18],
[0,17,1,14,18],
[0,2,3,4,14,18],
[0,2,3,4,14,18],
[0,7,8,9,14,18],
[0,7,8,9,14,18],
[0,7,8,9,14,18],
[0,7,8,9,14,18],
[0,7,8,9,14,18],
[0,10,11,12,14,18],
[0,10,11,12,14,18],
[0,13,14,18],
[0,13,14,18],
[0,13,14,18],
[0,7,8,9,14,18],
[0,7,8,9,14,18],
[0,10,11,12,14,18],
[0,10,11,12,14,18],
[0,10,11,12,14,18],
[0,10,11,12,14,18],
[0,13,14,18],
[0,13,14,18],
[0,13,14,18],
[0,13,14,18],
[0,13,14,18],
[0,13,14,18],
[0,13,14,18],
[0,13,14,18]]
private theorem checked14 : pathChecks 213 problemAt (stripRows Windows.band14 213) paths14 := by decide +kernel
theorem rows14 : ∀ a ∈ stripRows Windows.band14 213, NoisyRowExcluded 213 a :=
  excluded_by_paths (@hulls_checked) checked14

end Sharp.UniformTail.Multi213
