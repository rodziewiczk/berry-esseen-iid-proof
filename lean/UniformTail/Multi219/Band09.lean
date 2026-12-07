module

public import UniformTail.Multi219.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band09

@[expose] public section
namespace Sharp.UniformTail.Multi219
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths09 : List (List (Fin 10)) := [[0,1,9],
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
[0,1,9]]
private theorem checked09 : pathChecks 219 problemAt (stripRows Windows.band09 219) paths09 := by decide +kernel
theorem rows09 : ∀ a ∈ stripRows Windows.band09 219, NoisyRowExcluded 219 a :=
  excluded_by_paths (@hulls_checked) checked09

end Sharp.UniformTail.Multi219
