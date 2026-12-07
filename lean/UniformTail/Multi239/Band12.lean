module

public import UniformTail.Multi239.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band12

@[expose] public section
namespace Sharp.UniformTail.Multi239
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths12 : List (List (Fin 7)) := [[0,2,6],
[0,5,6],
[0,2,6],
[0,2,6],
[0,5,6],
[0,5,6],
[0,5,6],
[0,2,6],
[0,2,6],
[0,2,6],
[0,2,6],
[0,2,6],
[0,2,6],
[0,5,6],
[0,5,6],
[0,5,6],
[0,5,6],
[0,2,6],
[0,2,6],
[0,2,6],
[0,2,6],
[0,2,6],
[0,2,6],
[0,2,6],
[0,5,6],
[0,5,6],
[0,5,6],
[0,5,6],
[0,5,6],
[0,5,6],
[0,2,6],
[0,2,6],
[0,2,6],
[0,2,6],
[0,2,6],
[0,2,6],
[0,5,6],
[0,5,6],
[0,5,6],
[0,5,6],
[0,5,6],
[0,5,6],
[0,5,6],
[0,5,6],
[0,2,6],
[0,5,6],
[0,5,6],
[0,5,6],
[0,5,6],
[0,5,6],
[0,5,6],
[0,5,6],
[0,5,6],
[0,5,6],
[0,5,6],
[0,5,6],
[0,5,6],
[0,5,6]]
private theorem checked12 : pathChecks 239 problemAt (stripRows Windows.band12 239) paths12 := by decide +kernel
theorem rows12 : ∀ a ∈ stripRows Windows.band12 239, NoisyRowExcluded 239 a :=
  excluded_by_paths (@hulls_checked) checked12

end Sharp.UniformTail.Multi239
