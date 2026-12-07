module

public import UniformTail.Multi224.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band13

@[expose] public section
namespace Sharp.UniformTail.Multi224
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths13 : List (List (Fin 7)) := [[0,1,6],
[0,1,6],
[0,1,6],
[0,2,6],
[0,2,6],
[0,1,6],
[0,1,6],
[0,1,6],
[0,1,6],
[0,1,6],
[0,2,6],
[0,2,6],
[0,2,6],
[0,1,6],
[0,1,6],
[0,1,6],
[0,1,6],
[0,1,6],
[0,1,6],
[0,2,6],
[0,2,6],
[0,2,6],
[0,2,6],
[0,2,6],
[0,1,6],
[0,1,6],
[0,1,6],
[0,1,6],
[0,1,6],
[0,1,6],
[0,2,6],
[0,2,6],
[0,2,6],
[0,2,6],
[0,2,6],
[0,2,6],
[0,2,6],
[0,1,6],
[0,1,6],
[0,1,6],
[0,4,6],
[0,4,6],
[0,4,6],
[0,4,6],
[0,4,6],
[0,4,6],
[0,5,6],
[0,5,6],
[0,5,6],
[0,5,6],
[0,5,6],
[0,4,6],
[0,4,6],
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
private theorem checked13 : pathChecks 224 problemAt (stripRows Windows.band13 224) paths13 := by decide +kernel
theorem rows13 : ∀ a ∈ stripRows Windows.band13 224, NoisyRowExcluded 224 a :=
  excluded_by_paths (@hulls_checked) checked13

end Sharp.UniformTail.Multi224
