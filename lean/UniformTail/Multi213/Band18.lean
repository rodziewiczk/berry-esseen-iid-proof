module

public import UniformTail.Multi213.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band18

@[expose] public section
namespace Sharp.UniformTail.Multi213
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths18 : List (List (Fin 19)) := []
private theorem checked18 : pathChecks 213 problemAt (stripRows Windows.band18 213) paths18 := by decide +kernel
theorem rows18 : ∀ a ∈ stripRows Windows.band18 213, NoisyRowExcluded 213 a :=
  excluded_by_paths (@hulls_checked) checked18

end Sharp.UniformTail.Multi213
