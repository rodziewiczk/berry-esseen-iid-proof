module

public import UniformTail.Multi220.Strip220Exit1Data
public import UniformTail.PathCoverage

@[expose] public section
namespace Sharp.UniformTail.Strip220Exit1
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem excluded : HullExcluded problem :=
  excluded_by_moments (t:=problem) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) binary_valid checked guarded last_radii last_geometry impossible
theorem hull_noisy : NoisyHullExcluded problem := noisy_of_excluded (@excluded)

end Sharp.UniformTail.Strip220Exit1
