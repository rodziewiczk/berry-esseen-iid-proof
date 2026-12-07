module

public import UniformTail.Multi245.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band08

@[expose] public section
namespace Sharp.UniformTail.Multi245
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths08 : List (List (Fin 7)) := [[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,3,5],
[0,3,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,3,5],
[0,3,5],
[0,3,5],
[0,3,5],
[0,3,5],
[0,1,5],
[0,4,5],
[0,4,5],
[0,4,5],
[0,4,5],
[0,4,5],
[0,4,5],
[0,4,5],
[0,4,5],
[0,4,5],
[0,4,5],
[0,4,5],
[0,4,5]]
private theorem checked08 : pathChecks 245 problemAt (stripRows Windows.band08 245) paths08 := by decide +kernel
theorem rows08 : ∀ a ∈ stripRows Windows.band08 245, NoisyRowExcluded 245 a :=
  excluded_by_paths (@hulls_checked) checked08

end Sharp.UniformTail.Multi245
