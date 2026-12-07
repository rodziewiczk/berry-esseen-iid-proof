module

public import UniformTail.Multi199.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band12

@[expose] public section
namespace Sharp.UniformTail.Multi199
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths12 : List (List (Fin 2)) := [[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1],
[0,1]]
private theorem checked12 : pathChecks 199 problemAt (stripRows Windows.band12 199) paths12 := by decide +kernel
theorem rows12 : ∀ a ∈ stripRows Windows.band12 199, NoisyRowExcluded 199 a :=
  excluded_by_paths (@hulls_checked) checked12

end Sharp.UniformTail.Multi199
