module

public import UniformTail.Multi214.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band09

@[expose] public section
namespace Sharp.UniformTail.Multi214
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths09 : List (List (Fin 18)) := [[0,14,13,17],
[0,14,13,17],
[0,14,13,17],
[0,14,13,17],
[0,14,13,17],
[0,14,13,17],
[0,14,13,17],
[0,14,13,17],
[0,14,13,17],
[0,14,13,17]]
private theorem checked09 : pathChecks 214 problemAt (stripRows Windows.band09 214) paths09 := by decide +kernel
theorem rows09 : ∀ a ∈ stripRows Windows.band09 214, NoisyRowExcluded 214 a :=
  excluded_by_paths (@hulls_checked) checked09

end Sharp.UniformTail.Multi214
