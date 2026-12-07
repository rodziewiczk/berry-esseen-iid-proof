module

public import UniformTail.Multi278.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band13

@[expose] public section
namespace Sharp.UniformTail.Multi278
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths13 : List (List (Fin 2)) := [[0,1],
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
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1]]
private theorem checked13 : pathChecks 278 problemAt (stripRows Windows.band13 278) paths13 := by decide +kernel
theorem rows13 : ∀ a ∈ stripRows Windows.band13 278, NoisyRowExcluded 278 a :=
  excluded_by_paths (@hulls_checked) checked13

end Sharp.UniformTail.Multi278
