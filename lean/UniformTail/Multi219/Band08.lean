module

public import UniformTail.Multi219.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band08

@[expose] public section
namespace Sharp.UniformTail.Multi219
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths08 : List (List (Fin 10)) := [[0,1,9],
[0,1,9],
[0,1,9],
[0,1,9]]
private theorem checked08 : pathChecks 219 problemAt (stripRows Windows.band08 219) paths08 := by decide +kernel
theorem rows08 : ∀ a ∈ stripRows Windows.band08 219, NoisyRowExcluded 219 a :=
  excluded_by_paths (@hulls_checked) checked08

end Sharp.UniformTail.Multi219
