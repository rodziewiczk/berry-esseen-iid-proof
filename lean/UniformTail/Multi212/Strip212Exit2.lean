module

public import UniformTail.Multi212.Strip212Exit2Data
public import UniformTail.PathCoverage

@[expose] public section
namespace Sharp.UniformTail.Strip212Exit2
open Sharp.FixedIndex Sharp.ClusterSide
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem hull_noisy : NoisyHullExcluded problem := noisy_of_excluded (@excluded)

end Sharp.UniformTail.Strip212Exit2
