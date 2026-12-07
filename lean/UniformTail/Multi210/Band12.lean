module

public import UniformTail.Multi210.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band12

@[expose] public section
namespace Sharp.UniformTail.Multi210
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths12 : List (List (Fin 11)) := [[0,1,9,10],
[0,1,9,10],
[0,1,9,10],
[0,1,9,10],
[0,1,9,10],
[0,1,9,10],
[0,1,9,10],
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
[0,2,9,10],
[0,2,9,10],
[0,2,9,10],
[0,2,9,10],
[0,2,9,10],
[0,2,9,10],
[0,2,9,10],
[0,3,9,10],
[0,3,9,10],
[0,3,9,10],
[0,3,9,10],
[0,3,9,10],
[0,3,9,10],
[0,3,9,10],
[0,3,9,10],
[0,5,6,7,9,10],
[0,5,6,7,9,10],
[0,5,6,7,9,10]]
private theorem checked12 : pathChecks 210 problemAt (stripRows Windows.band12 210) paths12 := by decide +kernel
theorem rows12 : ∀ a ∈ stripRows Windows.band12 210, NoisyRowExcluded 210 a :=
  excluded_by_paths (@hulls_checked) checked12

end Sharp.UniformTail.Multi210
