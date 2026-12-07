module

public import UniformTail.Multi247.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band14

@[expose] public section
namespace Sharp.UniformTail.Multi247
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths14 : List (List (Fin 6)) := [[0,5,4],
[0,5,4],
[0,5,4],
[0,5,4],
[0,5,4],
[0,1,4],
[0,1,4],
[0,5,4],
[0,5,4],
[0,5,4],
[0,5,4],
[0,5,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,5,4],
[0,5,4],
[0,5,4],
[0,5,4],
[0,5,4],
[0,5,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,5,4],
[0,5,4],
[0,5,4],
[0,5,4],
[0,5,4],
[0,5,4],
[0,5,4],
[0,5,4],
[0,5,4],
[0,5,4],
[0,5,4],
[0,5,4],
[0,5,4],
[0,5,4],
[0,5,4],
[0,5,4]]
private theorem checked14 : pathChecks 247 problemAt (stripRows Windows.band14 247) paths14 := by decide +kernel
theorem rows14 : ∀ a ∈ stripRows Windows.band14 247, NoisyRowExcluded 247 a :=
  excluded_by_paths (@hulls_checked) checked14

end Sharp.UniformTail.Multi247
