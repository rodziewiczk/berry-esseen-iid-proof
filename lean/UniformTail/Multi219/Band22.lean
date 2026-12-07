module

public import UniformTail.Multi219.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band22

@[expose] public section
namespace Sharp.UniformTail.Multi219
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths22 : List (List (Fin 10)) := []
private theorem checked22 : pathChecks 219 problemAt (stripRows Windows.band22 219) paths22 := by decide +kernel
theorem rows22 : ∀ a ∈ stripRows Windows.band22 219, NoisyRowExcluded 219 a :=
  excluded_by_paths (@hulls_checked) checked22

end Sharp.UniformTail.Multi219
