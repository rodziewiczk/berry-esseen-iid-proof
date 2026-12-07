module

public import UniformTail.Multi239.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band18

@[expose] public section
namespace Sharp.UniformTail.Multi239
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths18 : List (List (Fin 7)) := []
private theorem checked18 : pathChecks 239 problemAt (stripRows Windows.band18 239) paths18 := by decide +kernel
theorem rows18 : ∀ a ∈ stripRows Windows.band18 239, NoisyRowExcluded 239 a :=
  excluded_by_paths (@hulls_checked) checked18

end Sharp.UniformTail.Multi239
