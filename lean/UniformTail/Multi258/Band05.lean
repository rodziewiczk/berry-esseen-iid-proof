module

public import UniformTail.Multi258.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band05

@[expose] public section
namespace Sharp.UniformTail.Multi258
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
private theorem checked05 : pathChecks 258 problemAt (stripRows Windows.band05 258) paths05 := by decide +kernel
theorem rows05 : ∀ a ∈ stripRows Windows.band05 258, NoisyRowExcluded 258 a :=
  excluded_by_paths (@hulls_checked) checked05

end Sharp.UniformTail.Multi258
