module

public import UniformTail.Multi232.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band13

@[expose] public section
namespace Sharp.UniformTail.Multi232
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths13 : List (List (Fin 7)) := [[0,5,6],
[0,5,6],
[0,2,6],
[0,2,6],
[0,5,6],
[0,5,6],
[0,5,6],
[0,2,6],
[0,2,6],
[0,2,6],
[0,2,6],
[0,2,6],
[0,5,6],
[0,5,6],
[0,5,6],
[0,5,6],
[0,2,6],
[0,2,6],
[0,2,6],
[0,2,6],
[0,2,6],
[0,2,6],
[0,5,6],
[0,5,6],
[0,5,6],
[0,5,6],
[0,5,6],
[0,5,6],
[0,2,6],
[0,2,6],
[0,2,6],
[0,2,6],
[0,2,6],
[0,2,6],
[0,5,6],
[0,5,6],
[0,5,6],
[0,5,6],
[0,5,6],
[0,5,6],
[0,5,6],
[0,5,6],
[0,2,6],
[0,5,6],
[0,5,6],
[0,5,6],
[0,5,6],
[0,5,6],
[0,5,6],
[0,5,6],
[0,5,6],
[0,5,6],
[0,5,6],
[0,5,6],
[0,5,6],
[0,5,6]]
private theorem checked13 : pathChecks 232 problemAt (stripRows Windows.band13 232) paths13 := by decide +kernel
theorem rows13 : ∀ a ∈ stripRows Windows.band13 232, NoisyRowExcluded 232 a :=
  excluded_by_paths (@hulls_checked) checked13

end Sharp.UniformTail.Multi232
