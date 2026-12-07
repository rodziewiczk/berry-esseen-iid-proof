module

public import UniformTail.Multi252.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band10

@[expose] public section
namespace Sharp.UniformTail.Multi252
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths10 : List (List (Fin 4)) := [[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,2,3],
[0,2,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,1,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3]]
private theorem checked10 : pathChecks 252 problemAt (stripRows Windows.band10 252) paths10 := by decide +kernel
theorem rows10 : ∀ a ∈ stripRows Windows.band10 252, NoisyRowExcluded 252 a :=
  excluded_by_paths (@hulls_checked) checked10

end Sharp.UniformTail.Multi252
