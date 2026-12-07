module

public import UniformTail.Multi244.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band06

@[expose] public section
namespace Sharp.UniformTail.Multi244
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths06 : List (List (Fin 7)) := [[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5]]
private theorem checked06 : pathChecks 244 problemAt (stripRows Windows.band06 244) paths06 := by decide +kernel
theorem rows06 : ∀ a ∈ stripRows Windows.band06 244, NoisyRowExcluded 244 a :=
  excluded_by_paths (@hulls_checked) checked06

end Sharp.UniformTail.Multi244
