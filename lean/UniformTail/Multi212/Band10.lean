module

public import UniformTail.Multi212.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band10

@[expose] public section
namespace Sharp.UniformTail.Multi212
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths10 : List (List (Fin 14)) := [[0,11,10,13],
[0,11,10,13],
[0,11,10,13],
[0,11,10,13],
[0,11,10,13],
[0,11,10,13],
[0,11,10,13],
[0,11,10,13],
[0,11,10,13],
[0,11,10,13],
[0,11,10,13],
[0,11,10,13],
[0,11,10,13],
[0,11,10,13],
[0,11,10,13],
[0,11,10,13],
[0,11,10,13],
[0,11,10,13],
[0,3,10,13],
[0,3,10,13],
[0,3,10,13],
[0,3,10,13],
[0,3,10,13]]
private theorem checked10 : pathChecks 212 problemAt (stripRows Windows.band10 212) paths10 := by decide +kernel
theorem rows10 : ∀ a ∈ stripRows Windows.band10 212, NoisyRowExcluded 212 a :=
  excluded_by_paths (@hulls_checked) checked10

end Sharp.UniformTail.Multi212
