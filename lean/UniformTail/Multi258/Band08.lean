module

public import UniformTail.Multi258.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band08

@[expose] public section
namespace Sharp.UniformTail.Multi258
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths08 : List (List (Fin 4)) := [[0,1,3],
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
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,2,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,1,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3],
[0,2,3]]
private theorem checked08 : pathChecks 258 problemAt (stripRows Windows.band08 258) paths08 := by decide +kernel
theorem rows08 : ∀ a ∈ stripRows Windows.band08 258, NoisyRowExcluded 258 a :=
  excluded_by_paths (@hulls_checked) checked08

end Sharp.UniformTail.Multi258
