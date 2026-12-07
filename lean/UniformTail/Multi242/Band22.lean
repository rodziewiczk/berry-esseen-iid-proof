module

public import UniformTail.Multi242.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band22

@[expose] public section
namespace Sharp.UniformTail.Multi242
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths22 : List (List (Fin 7)) := []
private theorem checked22 : pathChecks 242 problemAt (stripRows Windows.band22 242) paths22 := by decide +kernel
theorem rows22 : ∀ a ∈ stripRows Windows.band22 242, NoisyRowExcluded 242 a :=
  excluded_by_paths (@hulls_checked) checked22

end Sharp.UniformTail.Multi242
