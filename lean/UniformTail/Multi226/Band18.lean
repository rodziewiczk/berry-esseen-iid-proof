module

public import UniformTail.Multi226.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band18

@[expose] public section
namespace Sharp.UniformTail.Multi226
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths18 : List (List (Fin 8)) := []
private theorem checked18 : pathChecks 226 problemAt (stripRows Windows.band18 226) paths18 := by decide +kernel
theorem rows18 : ∀ a ∈ stripRows Windows.band18 226, NoisyRowExcluded 226 a :=
  excluded_by_paths (@hulls_checked) checked18

end Sharp.UniformTail.Multi226
