module

public import UniformTail.Multi213.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band09

@[expose] public section
namespace Sharp.UniformTail.Multi213
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths09 : List (List (Fin 19)) := [[0,15,14,18],
[0,15,14,18],
[0,15,14,18],
[0,15,14,18],
[0,15,14,18],
[0,15,14,18],
[0,15,14,18],
[0,15,14,18],
[0,15,14,18],
[0,15,14,18]]
private theorem checked09 : pathChecks 213 problemAt (stripRows Windows.band09 213) paths09 := by decide +kernel
theorem rows09 : ∀ a ∈ stripRows Windows.band09 213, NoisyRowExcluded 213 a :=
  excluded_by_paths (@hulls_checked) checked09

end Sharp.UniformTail.Multi213
