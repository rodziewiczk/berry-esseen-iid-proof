module

public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands
set_option maxRecDepth 8192
set_option maxHeartbeats 0

noncomputable def plan16 : BandPlan Fifteen.Seed.band16.val :=
  .high (by decide +kernel)

end Sharp.UniformTail.RootBands
