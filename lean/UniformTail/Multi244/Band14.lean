module

public import UniformTail.Multi244.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band14

@[expose] public section
namespace Sharp.UniformTail.Multi244
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths14 : List (List (Fin 7)) := [[0,2,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,2,5],
[0,2,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,2,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5],
[0,6,5]]
private theorem checked14 : pathChecks 244 problemAt (stripRows Windows.band14 244) paths14 := by decide +kernel
theorem rows14 : ∀ a ∈ stripRows Windows.band14 244, NoisyRowExcluded 244 a :=
  excluded_by_paths (@hulls_checked) checked14

end Sharp.UniformTail.Multi244
