module

public import UniformTail.Multi281.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band14

@[expose] public section
namespace Sharp.UniformTail.Multi281
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths14 : List (List (Fin 2)) := [[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1]]
private theorem checked14 : pathChecks 281 problemAt (stripRows Windows.band14 281) paths14 := by decide +kernel
theorem rows14 : ∀ a ∈ stripRows Windows.band14 281, NoisyRowExcluded 281 a :=
  excluded_by_paths (@hulls_checked) checked14

end Sharp.UniformTail.Multi281
