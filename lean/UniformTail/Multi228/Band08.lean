module

public import UniformTail.Multi228.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band08

@[expose] public section
namespace Sharp.UniformTail.Multi228
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths08 : List (List (Fin 8)) := [[0,1,7],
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
[0,1,7]]
private theorem checked08 : pathChecks 228 problemAt (stripRows Windows.band08 228) paths08 := by decide +kernel
theorem rows08 : ∀ a ∈ stripRows Windows.band08 228, NoisyRowExcluded 228 a :=
  excluded_by_paths (@hulls_checked) checked08

end Sharp.UniformTail.Multi228
