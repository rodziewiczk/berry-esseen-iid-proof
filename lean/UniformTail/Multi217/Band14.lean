module

public import UniformTail.Multi217.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band14

@[expose] public section
namespace Sharp.UniformTail.Multi217
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths14 : List (List (Fin 7)) := [[0,1,6],
[0,1,6],
[0,1,6],
[0,2,6],
[0,2,6],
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
private theorem checked14 : pathChecks 217 problemAt (stripRows Windows.band14 217) paths14 := by decide +kernel
theorem rows14 : ∀ a ∈ stripRows Windows.band14 217, NoisyRowExcluded 217 a :=
  excluded_by_paths (@hulls_checked) checked14

end Sharp.UniformTail.Multi217
