module

public import UniformTail.Multi226.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band09

@[expose] public section
namespace Sharp.UniformTail.Multi226
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths09 : List (List (Fin 8)) := [[0,1,7],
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
[0,1,7],
[0,1,7],
[0,1,7],
[0,1,7],
[0,1,7],
[0,3,7],
[0,3,7],
[0,1,7],
[0,3,7],
[0,3,7],
[0,3,7],
[0,3,7],
[0,3,7],
[0,3,7],
[0,3,7],
[0,3,7]]
private theorem checked09 : pathChecks 226 problemAt (stripRows Windows.band09 226) paths09 := by decide +kernel
theorem rows09 : ∀ a ∈ stripRows Windows.band09 226, NoisyRowExcluded 226 a :=
  excluded_by_paths (@hulls_checked) checked09

end Sharp.UniformTail.Multi226
