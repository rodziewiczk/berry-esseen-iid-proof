module

public import UniformTail.RootCatalog

@[expose] public section
namespace Sharp.UniformTail.RootBands
set_option maxRecDepth 8192
set_option maxHeartbeats 0

noncomputable def plan22 : BandPlan Fifteen.Seed.band22.val :=
  .high (by decide +kernel)

end Sharp.UniformTail.RootBands
