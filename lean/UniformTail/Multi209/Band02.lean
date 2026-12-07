module

public import UniformTail.Multi209.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band02

@[expose] public section
namespace Sharp.UniformTail.Multi209
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths02 : List (List (Fin 9)) := []
private theorem checked02 : pathChecks 209 problemAt (stripRows Windows.band02 209) paths02 := by decide +kernel
theorem rows02 : ∀ a ∈ stripRows Windows.band02 209, NoisyRowExcluded 209 a :=
  excluded_by_paths (@hulls_checked) checked02

end Sharp.UniformTail.Multi209
