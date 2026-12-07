module

public import UniformTail.Multi210.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band14

@[expose] public section
namespace Sharp.UniformTail.Multi210
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths14 : List (List (Fin 11)) := [[0,1,9,10],
[0,1,9,10],
[0,2,9,10],
[0,1,9,10],
[0,1,9,10],
[0,1,9,10],
[0,1,9,10],
[0,2,9,10],
[0,2,9,10],
[0,1,9,10],
[0,1,9,10],
[0,1,9,10],
[0,1,9,10],
[0,1,9,10],
[0,1,9,10],
[0,2,9,10],
[0,2,9,10],
[0,2,9,10],
[0,2,9,10],
[0,1,9,10],
[0,1,9,10],
[0,1,9,10],
[0,1,9,10],
[0,1,9,10],
[0,2,9,10],
[0,2,9,10],
[0,2,9,10],
[0,2,9,10],
[0,2,9,10],
[0,2,9,10],
[0,1,9,10],
[0,1,9,10],
[0,1,9,10],
[0,4,9,10],
[0,4,9,10],
[0,4,9,10],
[0,4,9,10],
[0,4,9,10],
[0,5,6,7,9,10],
[0,8,9,10],
[0,8,9,10],
[0,8,9,10],
[0,8,9,10],
[0,4,9,10],
[0,4,9,10],
[0,4,9,10],
[0,5,6,7,9,10],
[0,5,6,7,9,10],
[0,8,9,10],
[0,8,9,10],
[0,8,9,10],
[0,8,9,10],
[0,8,9,10],
[0,8,9,10],
[0,8,9,10],
[0,8,9,10],
[0,8,9,10]]
private theorem checked14 : pathChecks 210 problemAt (stripRows Windows.band14 210) paths14 := by decide +kernel
theorem rows14 : ∀ a ∈ stripRows Windows.band14 210, NoisyRowExcluded 210 a :=
  excluded_by_paths (@hulls_checked) checked14

end Sharp.UniformTail.Multi210
