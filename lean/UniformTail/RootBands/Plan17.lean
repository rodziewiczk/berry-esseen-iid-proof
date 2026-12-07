module

public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands
set_option maxRecDepth 8192
set_option maxHeartbeats 0

noncomputable def plan17 : BandPlan Fifteen.Seed.band17.val :=
  .high (by decide +kernel)

end Sharp.UniformTail.RootBands
