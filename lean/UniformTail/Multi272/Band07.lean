module

public import UniformTail.Multi272.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band07

@[expose] public section
namespace Sharp.UniformTail.Multi272
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths07 : List (List (Fin 3)) := [[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2],
[0,1,2]]
private theorem checked07 : pathChecks 272 problemAt (stripRows Windows.band07 272) paths07 := by decide +kernel
theorem rows07 : ∀ a ∈ stripRows Windows.band07 272, NoisyRowExcluded 272 a :=
  excluded_by_paths (@hulls_checked) checked07

end Sharp.UniformTail.Multi272
