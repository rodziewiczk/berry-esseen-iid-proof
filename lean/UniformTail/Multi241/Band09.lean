module

public import UniformTail.Multi241.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band09

@[expose] public section
namespace Sharp.UniformTail.Multi241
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
[0,1,6],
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
private theorem checked09 : pathChecks 241 problemAt (stripRows Windows.band09 241) paths09 := by decide +kernel
theorem rows09 : ∀ a ∈ stripRows Windows.band09 241, NoisyRowExcluded 241 a :=
  excluded_by_paths (@hulls_checked) checked09

end Sharp.UniformTail.Multi241
