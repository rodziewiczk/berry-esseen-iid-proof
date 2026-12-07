module

public import UniformTail.Multi266.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band09

@[expose] public section
namespace Sharp.UniformTail.Multi266
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths09 : List (List (Fin 3)) := [[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2]]
private theorem checked09 : pathChecks 266 problemAt (stripRows Windows.band09 266) paths09 := by decide +kernel
theorem rows09 : ∀ a ∈ stripRows Windows.band09 266, NoisyRowExcluded 266 a :=
  excluded_by_paths (@hulls_checked) checked09

end Sharp.UniformTail.Multi266
