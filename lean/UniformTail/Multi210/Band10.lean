module

public import UniformTail.Multi210.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band10

@[expose] public section
namespace Sharp.UniformTail.Multi210
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths10 : List (List (Fin 11)) := [[0,1,9,10],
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
[0,1,9,10],
[0,1,9,10],
[0,1,9,10],
[0,1,9,10],
[0,1,9,10]]
private theorem checked10 : pathChecks 210 problemAt (stripRows Windows.band10 210) paths10 := by decide +kernel
theorem rows10 : ∀ a ∈ stripRows Windows.band10 210, NoisyRowExcluded 210 a :=
  excluded_by_paths (@hulls_checked) checked10

end Sharp.UniformTail.Multi210
