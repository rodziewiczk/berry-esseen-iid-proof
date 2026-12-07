module

public import UniformTail.Multi219.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band12

@[expose] public section
namespace Sharp.UniformTail.Multi219
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths12 : List (List (Fin 10)) := [[0,2,9],
[0,2,9],
[0,2,9],
[0,2,9],
[0,2,9],
[0,2,9],
[0,2,9],
[0,2,9],
[0,4,9],
[0,2,9],
[0,2,9],
[0,2,9],
[0,2,9],
[0,2,9],
[0,2,9],
[0,2,9],
[0,3,9],
[0,4,9],
[0,4,9],
[0,2,9],
[0,2,9],
[0,2,9],
[0,2,9],
[0,2,9],
[0,2,9],
[0,3,9],
[0,4,9],
[0,4,9],
[0,4,9],
[0,4,9],
[0,2,9],
[0,2,9],
[0,2,9],
[0,2,9],
[0,4,9],
[0,4,9],
[0,4,9],
[0,4,9],
[0,4,9],
[0,4,9],
[0,4,9],
[0,4,9],
[0,6,9],
[0,6,9],
[0,6,9],
[0,6,9],
[0,6,9],
[0,6,9],
[0,6,9],
[0,6,9],
[0,6,9],
[0,7,9],
[0,7,9],
[0,7,9],
[0,7,9],
[0,7,9]]
private theorem checked12 : pathChecks 219 problemAt (stripRows Windows.band12 219) paths12 := by decide +kernel
theorem rows12 : ∀ a ∈ stripRows Windows.band12 219, NoisyRowExcluded 219 a :=
  excluded_by_paths (@hulls_checked) checked12

end Sharp.UniformTail.Multi219
