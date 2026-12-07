module

public import UniformTail.Multi243.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band09

@[expose] public section
namespace Sharp.UniformTail.Multi243
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths09 : List (List (Fin 7)) := [[0,1,6],
[0,1,6],
[0,1,6],
[0,1,6],
[0,1,6],
[0,1,6],
[0,1,6],
[0,1,6],
[0,1,6],
[0,1,6],
[0,1,6],
[0,1,6],
[0,1,6],
[0,1,6],
[0,1,6],
[0,1,6],
[0,1,6],
[0,1,6],
[0,1,6],
[0,3,6],
[0,3,6],
[0,1,6],
[0,1,6],
[0,1,6],
[0,1,6],
[0,1,6],
[0,1,6],
[0,1,6],
[0,3,6],
[0,3,6],
[0,3,6],
[0,3,6],
[0,1,6],
[0,1,6],
[0,1,6],
[0,1,6],
[0,1,6],
[0,3,6],
[0,3,6],
[0,3,6],
[0,3,6],
[0,3,6],
[0,3,6],
[0,3,6],
[0,3,6],
[0,4,6],
[0,4,6],
[0,4,6],
[0,4,6],
[0,4,6],
[0,4,6],
[0,4,6],
[0,4,6],
[0,4,6],
[0,4,6],
[0,4,6],
[0,4,6],
[0,4,6],
[0,4,6]]
private theorem checked09 : pathChecks 243 problemAt (stripRows Windows.band09 243) paths09 := by decide +kernel
theorem rows09 : ∀ a ∈ stripRows Windows.band09 243, NoisyRowExcluded 243 a :=
  excluded_by_paths (@hulls_checked) checked09

end Sharp.UniformTail.Multi243
