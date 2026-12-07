module

public import UniformTail.Multi214.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band10

@[expose] public section
namespace Sharp.UniformTail.Multi214
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths10 : List (List (Fin 18)) := [[0,14,13,17],
[0,14,13,17],
[0,14,13,17],
[0,14,13,17],
[0,14,13,17],
[0,14,13,17],
[0,14,13,17],
[0,14,13,17],
[0,14,13,17],
[0,14,13,17],
[0,14,13,17],
[0,14,13,17],
[0,14,13,17],
[0,14,13,17],
[0,14,13,17],
[0,14,13,17],
[0,14,13,17],
[0,14,13,17],
[0,14,13,17],
[0,14,13,17],
[0,14,13,17],
[0,4,13,17],
[0,4,13,17],
[0,4,13,17],
[0,4,13,17],
[0,4,13,17],
[0,4,13,17],
[0,4,13,17],
[0,4,13,17]]
private theorem checked10 : pathChecks 214 problemAt (stripRows Windows.band10 214) paths10 := by decide +kernel
theorem rows10 : ∀ a ∈ stripRows Windows.band10 214, NoisyRowExcluded 214 a :=
  excluded_by_paths (@hulls_checked) checked10

end Sharp.UniformTail.Multi214
