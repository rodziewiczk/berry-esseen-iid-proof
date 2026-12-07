module

public import UniformTail.Multi208.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band10

@[expose] public section
namespace Sharp.UniformTail.Multi208
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths10 : List (List (Fin 6)) := [[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5],
[0,1,5]]
private theorem checked10 : pathChecks 208 problemAt (stripRows Windows.band10 208) paths10 := by decide +kernel
theorem rows10 : ∀ a ∈ stripRows Windows.band10 208, NoisyRowExcluded 208 a :=
  excluded_by_paths (@hulls_checked) checked10

end Sharp.UniformTail.Multi208
