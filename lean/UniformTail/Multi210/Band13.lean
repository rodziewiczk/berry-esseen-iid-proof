module

public import UniformTail.Multi210.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band13

@[expose] public section
namespace Sharp.UniformTail.Multi210
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths13 : List (List (Fin 11)) := [[0,1,9,10],
[0,1,9,10],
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
[0,1,9,10],
[0,1,9,10],
[0,1,9,10],
[0,2,9,10],
[0,2,9,10],
[0,2,9,10],
[0,2,9,10],
[0,2,9,10],
[0,2,9,10],
[0,2,9,10],
[0,2,9,10],
[0,4,9,10],
[0,4,9,10],
[0,4,9,10],
[0,4,9,10],
[0,4,9,10],
[0,4,9,10],
[0,5,6,7,9,10],
[0,5,6,7,9,10],
[0,5,6,7,9,10],
[0,5,6,7,9,10],
[0,5,6,7,9,10],
[0,5,6,7,9,10],
[0,5,6,7,9,10]]
private theorem checked13 : pathChecks 210 problemAt (stripRows Windows.band13 210) paths13 := by decide +kernel
theorem rows13 : ∀ a ∈ stripRows Windows.band13 210, NoisyRowExcluded 210 a :=
  excluded_by_paths (@hulls_checked) checked13

end Sharp.UniformTail.Multi210
