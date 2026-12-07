module

public import UniformTail.Multi245.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band10

@[expose] public section
namespace Sharp.UniformTail.Multi245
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
private theorem checked10 : pathChecks 245 problemAt (stripRows Windows.band10 245) paths10 := by decide +kernel
theorem rows10 : ∀ a ∈ stripRows Windows.band10 245, NoisyRowExcluded 245 a :=
  excluded_by_paths (@hulls_checked) checked10

end Sharp.UniformTail.Multi245
