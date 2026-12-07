module

public import UniformTail.Multi219.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band15

@[expose] public section
namespace Sharp.UniformTail.Multi219
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths15 : List (List (Fin 10)) := []
private theorem checked15 : pathChecks 219 problemAt (stripRows Windows.band15 219) paths15 := by decide +kernel
theorem rows15 : ∀ a ∈ stripRows Windows.band15 219, NoisyRowExcluded 219 a :=
  excluded_by_paths (@hulls_checked) checked15

end Sharp.UniformTail.Multi219
