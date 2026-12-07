module

public import UniformTail.Multi199.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band10

@[expose] public section
namespace Sharp.UniformTail.Multi199
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths10 : List (List (Fin 2)) := []
private theorem checked10 : pathChecks 199 problemAt (stripRows Windows.band10 199) paths10 := by decide +kernel
theorem rows10 : ∀ a ∈ stripRows Windows.band10 199, NoisyRowExcluded 199 a :=
  excluded_by_paths (@hulls_checked) checked10

end Sharp.UniformTail.Multi199
