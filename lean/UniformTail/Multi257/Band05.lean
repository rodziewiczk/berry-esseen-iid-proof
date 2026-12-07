module

public import UniformTail.Multi257.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band05

@[expose] public section
namespace Sharp.UniformTail.Multi257
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths05 : List (List (Fin 4)) := [[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3]]
private theorem checked05 : pathChecks 257 problemAt (stripRows Windows.band05 257) paths05 := by decide +kernel
theorem rows05 : ∀ a ∈ stripRows Windows.band05 257, NoisyRowExcluded 257 a :=
  excluded_by_paths (@hulls_checked) checked05

end Sharp.UniformTail.Multi257
