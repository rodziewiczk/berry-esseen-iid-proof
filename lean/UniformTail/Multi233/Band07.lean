module

public import UniformTail.Multi233.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band07

@[expose] public section
namespace Sharp.UniformTail.Multi233
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths07 : List (List (Fin 7)) := [[0,1,6],
[0,1,6],
[0,1,6],
[0,1,6],
[0,1,6],
[0,1,6],
[0,1,6],
[0,1,6],
[0,1,6],
[0,1,6],
[0,1,6]]
private theorem checked07 : pathChecks 233 problemAt (stripRows Windows.band07 233) paths07 := by decide +kernel
theorem rows07 : ∀ a ∈ stripRows Windows.band07 233, NoisyRowExcluded 233 a :=
  excluded_by_paths (@hulls_checked) checked07

end Sharp.UniformTail.Multi233
