module

public import UniformTail.Multi256.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band13

@[expose] public section
namespace Sharp.UniformTail.Multi256
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths13 : List (List (Fin 4)) := [[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2],
[0,3,2]]
private theorem checked13 : pathChecks 256 problemAt (stripRows Windows.band13 256) paths13 := by decide +kernel
theorem rows13 : ∀ a ∈ stripRows Windows.band13 256, NoisyRowExcluded 256 a :=
  excluded_by_paths (@hulls_checked) checked13

end Sharp.UniformTail.Multi256
