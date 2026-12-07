module

public import UniformTail.Multi200.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band10

@[expose] public section
namespace Sharp.UniformTail.Multi200
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths10 : List (List (Fin 2)) := [[0,1],
[0,1],
[0,1]]
private theorem checked10 : pathChecks 200 problemAt (stripRows Windows.band10 200) paths10 := by decide +kernel
theorem rows10 : ∀ a ∈ stripRows Windows.band10 200, NoisyRowExcluded 200 a :=
  excluded_by_paths (@hulls_checked) checked10

end Sharp.UniformTail.Multi200
