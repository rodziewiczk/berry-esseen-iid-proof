module

public import UniformTail.Multi212.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band09

@[expose] public section
namespace Sharp.UniformTail.Multi212
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths09 : List (List (Fin 14)) := [[0,11,10,13],
[0,11,10,13],
[0,11,10,13],
[0,11,10,13],
[0,11,10,13],
[0,11,10,13],
[0,11,10,13],
[0,11,10,13]]
private theorem checked09 : pathChecks 212 problemAt (stripRows Windows.band09 212) paths09 := by decide +kernel
theorem rows09 : ∀ a ∈ stripRows Windows.band09 212, NoisyRowExcluded 212 a :=
  excluded_by_paths (@hulls_checked) checked09

end Sharp.UniformTail.Multi212
