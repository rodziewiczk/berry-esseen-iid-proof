module

public import UniformTail.Multi236.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band14

@[expose] public section
namespace Sharp.UniformTail.Multi236
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths14 : List (List (Fin 7)) := [[0,6,5],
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
[0,2,5],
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
[0,6,5]]
private theorem checked14 : pathChecks 236 problemAt (stripRows Windows.band14 236) paths14 := by decide +kernel
theorem rows14 : ∀ a ∈ stripRows Windows.band14 236, NoisyRowExcluded 236 a :=
  excluded_by_paths (@hulls_checked) checked14

end Sharp.UniformTail.Multi236
