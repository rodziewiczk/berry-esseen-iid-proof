module

public import UniformTail.Multi220.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band10

@[expose] public section
namespace Sharp.UniformTail.Multi220
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths10 : List (List (Fin 12)) := [[0,1,9],
[0,1,9],
[0,1,9],
[0,1,9],
[0,1,9],
[0,1,9],
[0,1,9],
[0,1,9],
[0,1,9],
[0,1,9],
[0,1,9],
[0,1,9],
[0,1,9],
[0,1,9],
[0,1,9],
[0,1,9],
[0,1,9],
[0,1,9],
[0,4,9],
[0,4,9],
[0,1,9],
[0,1,9],
[0,1,9],
[0,1,9],
[0,4,9],
[0,4,9],
[0,4,9],
[0,4,9],
[0,4,9],
[0,4,9],
[0,4,9],
[0,4,9],
[0,4,9],
[0,4,9],
[0,4,9],
[0,4,9],
[0,4,9],
[0,4,9]]
private theorem checked10 : pathChecks 220 problemAt (stripRows Windows.band10 220) paths10 := by decide +kernel
theorem rows10 : ∀ a ∈ stripRows Windows.band10 220, NoisyRowExcluded 220 a :=
  excluded_by_paths (@hulls_checked) checked10

end Sharp.UniformTail.Multi220
