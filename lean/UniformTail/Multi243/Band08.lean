module

public import UniformTail.Multi243.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band08

@[expose] public section
namespace Sharp.UniformTail.Multi243
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths08 : List (List (Fin 7)) := [[0,1,6],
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
[0,3,6],
[0,3,6],
[0,3,6],
[0,3,6],
[0,3,6],
[0,1,6],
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
[0,4,6]]
private theorem checked08 : pathChecks 243 problemAt (stripRows Windows.band08 243) paths08 := by decide +kernel
theorem rows08 : ∀ a ∈ stripRows Windows.band08 243, NoisyRowExcluded 243 a :=
  excluded_by_paths (@hulls_checked) checked08

end Sharp.UniformTail.Multi243
