module

public import UniformTail.Multi250.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band11

@[expose] public section
namespace Sharp.UniformTail.Multi250
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths11 : List (List (Fin 5)) := [[0,1,3],
[0,4,3],
[0,4,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3],
[0,4,3]]
private theorem checked11 : pathChecks 250 problemAt (stripRows Windows.band11 250) paths11 := by decide +kernel
theorem rows11 : ∀ a ∈ stripRows Windows.band11 250, NoisyRowExcluded 250 a :=
  excluded_by_paths (@hulls_checked) checked11

end Sharp.UniformTail.Multi250
