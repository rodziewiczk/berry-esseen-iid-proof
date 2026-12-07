module

public import UniformTail.Multi213.Hulls
public import UniformTail.PathCoverage
public import UniformTail.Windows.Band11

@[expose] public section
namespace Sharp.UniformTail.Multi213
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def paths11 : List (List (Fin 19)) := [[0,15,14,18],
[0,15,14,18],
[0,15,14,18],
[0,15,14,18],
[0,15,14,18],
[0,15,14,18],
[0,15,14,18],
[0,15,14,18],
[0,15,14,18],
[0,15,14,18],
[0,15,14,18],
[0,15,14,18],
[0,15,14,18],
[0,15,14,18],
[0,15,14,18],
[0,15,14,18],
[0,15,14,18],
[0,15,14,18],
[0,5,14,18],
[0,5,14,18],
[0,15,14,18],
[0,15,14,18],
[0,15,14,18],
[0,15,14,18],
[0,5,14,18],
[0,5,14,18],
[0,5,14,18],
[0,5,14,18],
[0,6,14,18],
[0,6,14,18],
[0,6,14,18],
[0,6,14,18],
[0,6,14,18],
[0,6,14,18],
[0,6,14,18],
[0,6,14,18],
[0,6,14,18],
[0,6,14,18]]
private theorem checked11 : pathChecks 213 problemAt (stripRows Windows.band11 213) paths11 := by decide +kernel
theorem rows11 : ∀ a ∈ stripRows Windows.band11 213, NoisyRowExcluded 213 a :=
  excluded_by_paths (@hulls_checked) checked11

end Sharp.UniformTail.Multi213
