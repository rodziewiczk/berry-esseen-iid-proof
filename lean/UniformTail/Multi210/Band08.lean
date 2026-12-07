module

public import UniformTail.Multi210.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band08

@[expose] public section
namespace Sharp.UniformTail.Multi210
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths08 : List (List (Fin 11)) := []
private theorem checked08 : pathChecks 210 problemAt (stripRows Windows.band08 210) paths08 := by decide +kernel
theorem rows08 : ∀ a ∈ stripRows Windows.band08 210, NoisyRowExcluded 210 a :=
  excluded_by_paths (@hulls_checked) checked08

end Sharp.UniformTail.Multi210
