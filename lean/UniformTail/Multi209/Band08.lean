module

public import UniformTail.Multi209.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band08

@[expose] public section
namespace Sharp.UniformTail.Multi209
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths08 : List (List (Fin 9)) := []
private theorem checked08 : pathChecks 209 problemAt (stripRows Windows.band08 209) paths08 := by decide +kernel
theorem rows08 : ∀ a ∈ stripRows Windows.band08 209, NoisyRowExcluded 209 a :=
  excluded_by_paths (@hulls_checked) checked08

end Sharp.UniformTail.Multi209
