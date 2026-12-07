module

public import UniformTail.Multi244.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band10

@[expose] public section
namespace Sharp.UniformTail.Multi244
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths10 : List (List (Fin 7)) := [[0,2,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,3,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,3,5],
[0,3,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,3,5],
[0,3,5],
[0,3,5],
[0,3,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,3,5],
[0,3,5],
[0,3,5],
[0,3,5],
[0,3,5],
[0,3,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,4,5],
[0,4,5],
[0,4,5],
[0,4,5],
[0,4,5],
[0,4,5],
[0,4,5],
[0,4,5],
[0,4,5],
[0,4,5],
[0,4,5],
[0,4,5],
[0,4,5],
[0,4,5],
[0,4,5],
[0,4,5],
[0,4,5],
[0,4,5],
[0,4,5],
[0,4,5],
[0,4,5],
[0,4,5],
[0,4,5]]
private theorem checked10 : pathChecks 244 problemAt (stripRows Windows.band10 244) paths10 := by decide +kernel
theorem rows10 : ∀ a ∈ stripRows Windows.band10 244, NoisyRowExcluded 244 a :=
  excluded_by_paths (@hulls_checked) checked10

end Sharp.UniformTail.Multi244
