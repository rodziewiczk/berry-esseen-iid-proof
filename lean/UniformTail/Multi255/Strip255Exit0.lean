module

public import UniformTail.Multi255.Strip255Exit0Data
public import UniformTail.PathCoverage

@[expose] public section
namespace Sharp.UniformTail.Strip255Exit0
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem excluded : HullExcluded problem :=
  excluded_by_moments (t:=problem) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) binary_valid checked guarded last_radii last_geometry impossible
theorem hull_noisy : NoisyHullExcluded problem := noisy_of_excluded (@excluded)

end Sharp.UniformTail.Strip255Exit0
