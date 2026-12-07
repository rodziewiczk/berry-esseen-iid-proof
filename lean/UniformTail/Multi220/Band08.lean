module

public import UniformTail.Multi220.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band08

@[expose] public section
namespace Sharp.UniformTail.Multi220
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths08 : List (List (Fin 12)) := [[0,1,9],
[0,1,9],
[0,1,9],
[0,1,9],
[0,1,9]]
private theorem checked08 : pathChecks 220 problemAt (stripRows Windows.band08 220) paths08 := by decide +kernel
theorem rows08 : ∀ a ∈ stripRows Windows.band08 220, NoisyRowExcluded 220 a :=
  excluded_by_paths (@hulls_checked) checked08

end Sharp.UniformTail.Multi220
