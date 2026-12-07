module

public import UniformTail.Multi211.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band10

@[expose] public section
namespace Sharp.UniformTail.Multi211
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
[0,11,10,13]]
private theorem checked10 : pathChecks 211 problemAt (stripRows Windows.band10 211) paths10 := by decide +kernel
theorem rows10 : ∀ a ∈ stripRows Windows.band10 211, NoisyRowExcluded 211 a :=
  excluded_by_paths (@hulls_checked) checked10

end Sharp.UniformTail.Multi211
