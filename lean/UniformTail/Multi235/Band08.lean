module

public import UniformTail.Multi235.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band08

@[expose] public section
namespace Sharp.UniformTail.Multi235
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
[0,3,6],
[0,3,6],
[0,3,6],
[0,3,6],
[0,3,6],
[0,3,6],
[0,3,6]]
private theorem checked08 : pathChecks 235 problemAt (stripRows Windows.band08 235) paths08 := by decide +kernel
theorem rows08 : ∀ a ∈ stripRows Windows.band08 235, NoisyRowExcluded 235 a :=
  excluded_by_paths (@hulls_checked) checked08

end Sharp.UniformTail.Multi235
