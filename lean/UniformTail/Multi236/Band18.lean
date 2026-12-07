module

public import UniformTail.Multi236.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band18

@[expose] public section
namespace Sharp.UniformTail.Multi236
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths18 : List (List (Fin 7)) := []
private theorem checked18 : pathChecks 236 problemAt (stripRows Windows.band18 236) paths18 := by decide +kernel
theorem rows18 : ∀ a ∈ stripRows Windows.band18 236, NoisyRowExcluded 236 a :=
  excluded_by_paths (@hulls_checked) checked18

end Sharp.UniformTail.Multi236
