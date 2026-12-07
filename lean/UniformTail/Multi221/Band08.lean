module

public import UniformTail.Multi221.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band08

@[expose] public section
namespace Sharp.UniformTail.Multi221
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths08 : List (List (Fin 10)) := [[0,1,8],
[0,1,8],
[0,1,8],
[0,1,8],
[0,1,8]]
private theorem checked08 : pathChecks 221 problemAt (stripRows Windows.band08 221) paths08 := by decide +kernel
theorem rows08 : ∀ a ∈ stripRows Windows.band08 221, NoisyRowExcluded 221 a :=
  excluded_by_paths (@hulls_checked) checked08

end Sharp.UniformTail.Multi221
