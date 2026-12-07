module

public import UniformTail.Multi225.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band08

@[expose] public section
namespace Sharp.UniformTail.Multi225
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths08 : List (List (Fin 6)) := [[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5]]
private theorem checked08 : pathChecks 225 problemAt (stripRows Windows.band08 225) paths08 := by decide +kernel
theorem rows08 : ∀ a ∈ stripRows Windows.band08 225, NoisyRowExcluded 225 a :=
  excluded_by_paths (@hulls_checked) checked08

end Sharp.UniformTail.Multi225
