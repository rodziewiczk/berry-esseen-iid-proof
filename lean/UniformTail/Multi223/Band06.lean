module

public import UniformTail.Multi223.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band06

@[expose] public section
namespace Sharp.UniformTail.Multi223
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths06 : List (List (Fin 8)) := []
private theorem checked06 : pathChecks 223 problemAt (stripRows Windows.band06 223) paths06 := by decide +kernel
theorem rows06 : ∀ a ∈ stripRows Windows.band06 223, NoisyRowExcluded 223 a :=
  excluded_by_paths (@hulls_checked) checked06

end Sharp.UniformTail.Multi223
