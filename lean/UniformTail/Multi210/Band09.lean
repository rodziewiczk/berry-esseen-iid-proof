module

public import UniformTail.Multi210.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band09

@[expose] public section
namespace Sharp.UniformTail.Multi210
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths09 : List (List (Fin 11)) := [[0,1,9,10],
[0,1,9,10],
[0,1,9,10],
[0,1,9,10]]
private theorem checked09 : pathChecks 210 problemAt (stripRows Windows.band09 210) paths09 := by decide +kernel
theorem rows09 : ∀ a ∈ stripRows Windows.band09 210, NoisyRowExcluded 210 a :=
  excluded_by_paths (@hulls_checked) checked09

end Sharp.UniformTail.Multi210
