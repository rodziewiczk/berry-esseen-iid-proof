module

public import UniformTail.Multi200.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band11

@[expose] public section
namespace Sharp.UniformTail.Multi200
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths11 : List (List (Fin 2)) := [[0,1],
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
private theorem checked11 : pathChecks 200 problemAt (stripRows Windows.band11 200) paths11 := by decide +kernel
theorem rows11 : ∀ a ∈ stripRows Windows.band11 200, NoisyRowExcluded 200 a :=
  excluded_by_paths (@hulls_checked) checked11

end Sharp.UniformTail.Multi200
