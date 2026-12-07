module

public import UniformTail.Multi206.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band14

@[expose] public section
namespace Sharp.UniformTail.Multi206
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths14 : List (List (Fin 5)) := [[0,1,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,2,4],
[0,2,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,2,4],
[0,2,4],
[0,2,4],
[0,2,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,2,4],
[0,2,4],
[0,2,4],
[0,2,4],
[0,2,4],
[0,2,4],
[0,1,4],
[0,1,4],
[0,1,4],
[0,2,4],
[0,3,4],
[0,3,4],
[0,3,4],
[0,3,4],
[0,3,4],
[0,3,4],
[0,3,4],
[0,3,4],
[0,3,4],
[0,3,4],
[0,3,4],
[0,3,4],
[0,3,4],
[0,3,4],
[0,3,4],
[0,3,4],
[0,3,4],
[0,3,4],
[0,3,4],
[0,3,4],
[0,3,4],
[0,3,4]]
private theorem checked14 : pathChecks 206 problemAt (stripRows Windows.band14 206) paths14 := by decide +kernel
theorem rows14 : ∀ a ∈ stripRows Windows.band14 206, NoisyRowExcluded 206 a :=
  excluded_by_paths (@hulls_checked) checked14

end Sharp.UniformTail.Multi206
