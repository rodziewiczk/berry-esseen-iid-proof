module

public import UniformTail.RootBands.Band352
public import UniformTail.RootBands.Band353
public import UniformTail.RootBands.Band354
public import UniformTail.RootBands.Band355
public import UniformTail.RootBands.Band356
public import UniformTail.RootBands.Band357
public import UniformTail.RootBands.Band358
public import UniformTail.RootBands.Band359
public import UniformTail.RootBands.Band360
public import UniformTail.RootBands.Band361
public import UniformTail.RootBands.Band362
public import UniformTail.RootBands.Band363
public import UniformTail.RootBands.Band364
public import UniformTail.RootBands.Band365
public import UniformTail.RootBands.Band366
public import UniformTail.RootBands.Band367
public import UniformTail.RootBands.Band368
public import UniformTail.RootBands.Band369
public import UniformTail.RootBands.Band370
public import UniformTail.RootBands.Band371
public import UniformTail.RootBands.Band372
public import UniformTail.RootBands.Band373
public import UniformTail.RootBands.Band374
public import UniformTail.RootBands.Band375
public import UniformTail.RootBands.Band376
public import UniformTail.RootBands.Band377
public import UniformTail.RootBands.Band378
public import UniformTail.RootBands.Band379
public import UniformTail.RootBands.Band380
public import UniformTail.RootBands.Band381
public import UniformTail.RootBands.Band382
public import UniformTail.RootBands.Band383

@[expose] public section
namespace Sharp.UniformTail.RootBands
set_option maxRecDepth 8192
set_option maxHeartbeats 0

noncomputable def plan11 : BandPlan Fifteen.Seed.band11.val :=
  .replay (by decide +kernel) fun j => match j with
  | ⟨0, _⟩ => Band352.sheet
  | ⟨1, _⟩ => Band353.sheet
  | ⟨2, _⟩ => Band354.sheet
  | ⟨3, _⟩ => Band355.sheet
  | ⟨4, _⟩ => Band356.sheet
  | ⟨5, _⟩ => Band357.sheet
  | ⟨6, _⟩ => Band358.sheet
  | ⟨7, _⟩ => Band359.sheet
  | ⟨8, _⟩ => Band360.sheet
  | ⟨9, _⟩ => Band361.sheet
  | ⟨10, _⟩ => Band362.sheet
  | ⟨11, _⟩ => Band363.sheet
  | ⟨12, _⟩ => Band364.sheet
  | ⟨13, _⟩ => Band365.sheet
  | ⟨14, _⟩ => Band366.sheet
  | ⟨15, _⟩ => Band367.sheet
  | ⟨16, _⟩ => Band368.sheet
  | ⟨17, _⟩ => Band369.sheet
  | ⟨18, _⟩ => Band370.sheet
  | ⟨19, _⟩ => Band371.sheet
  | ⟨20, _⟩ => Band372.sheet
  | ⟨21, _⟩ => Band373.sheet
  | ⟨22, _⟩ => Band374.sheet
  | ⟨23, _⟩ => Band375.sheet
  | ⟨24, _⟩ => Band376.sheet
  | ⟨25, _⟩ => Band377.sheet
  | ⟨26, _⟩ => Band378.sheet
  | ⟨27, _⟩ => Band379.sheet
  | ⟨28, _⟩ => Band380.sheet
  | ⟨29, _⟩ => Band381.sheet
  | ⟨30, _⟩ => Band382.sheet
  | ⟨31, _⟩ => Band383.sheet
  | ⟨j+32, h⟩ => by change j+32 < 32 at h; omega

end Sharp.UniformTail.RootBands
