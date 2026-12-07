module

public import UniformTail.Multi223.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band10

@[expose] public section
namespace Sharp.UniformTail.Multi223
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths10 : List (List (Fin 8)) := [[0,1,7],
[0,1,7],
[0,1,7],
[0,1,7],
[0,1,7],
[0,1,7],
[0,1,7],
[0,1,7],
[0,1,7],
[0,1,7],
[0,1,7],
[0,1,7],
[0,1,7],
[0,1,7],
[0,1,7],
[0,1,7],
[0,1,7],
[0,1,7],
[0,1,7],
[0,1,7],
[0,3,7],
[0,3,7],
[0,1,7],
[0,1,7],
[0,1,7],
[0,1,7],
[0,3,7],
[0,3,7],
[0,3,7],
[0,3,7],
[0,3,7],
[0,3,7],
[0,4,7],
[0,4,7],
[0,4,7],
[0,4,7],
[0,4,7],
[0,4,7],
[0,4,7],
[0,4,7],
[0,4,7],
[0,4,7]]
private theorem checked10 : pathChecks 223 problemAt (stripRows Windows.band10 223) paths10 := by decide +kernel
theorem rows10 : ∀ a ∈ stripRows Windows.band10 223, NoisyRowExcluded 223 a :=
  excluded_by_paths (@hulls_checked) checked10

end Sharp.UniformTail.Multi223
