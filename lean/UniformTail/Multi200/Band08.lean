module

public import UniformTail.Multi200.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band08

@[expose] public section
namespace Sharp.UniformTail.Multi200
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths08 : List (List (Fin 2)) := []
private theorem checked08 : pathChecks 200 problemAt (stripRows Windows.band08 200) paths08 := by decide +kernel
theorem rows08 : ∀ a ∈ stripRows Windows.band08 200, NoisyRowExcluded 200 a :=
  excluded_by_paths (@hulls_checked) checked08

end Sharp.UniformTail.Multi200
