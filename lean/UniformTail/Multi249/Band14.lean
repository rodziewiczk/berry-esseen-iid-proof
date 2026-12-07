module

public import UniformTail.Multi249.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band14

@[expose] public section
namespace Sharp.UniformTail.Multi249
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths14 : List (List (Fin 5)) := [[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,1,3],
[0,1,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3]]
private theorem checked14 : pathChecks 249 problemAt (stripRows Windows.band14 249) paths14 := by decide +kernel
theorem rows14 : ∀ a ∈ stripRows Windows.band14 249, NoisyRowExcluded 249 a :=
  excluded_by_paths (@hulls_checked) checked14

end Sharp.UniformTail.Multi249
