module

public import UniformTail.Multi209.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band10

@[expose] public section
namespace Sharp.UniformTail.Multi209
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths10 : List (List (Fin 9)) := [[0,1,8],
[0,1,8],
[0,1,8],
[0,1,8],
[0,1,8],
[0,1,8],
[0,1,8],
[0,1,8],
[0,1,8],
[0,1,8],
[0,1,8],
[0,1,8],
[0,1,8],
[0,1,8],
[0,1,8],
[0,1,8],
[0,1,8]]
private theorem checked10 : pathChecks 209 problemAt (stripRows Windows.band10 209) paths10 := by decide +kernel
theorem rows10 : ∀ a ∈ stripRows Windows.band10 209, NoisyRowExcluded 209 a :=
  excluded_by_paths (@hulls_checked) checked10

end Sharp.UniformTail.Multi209
