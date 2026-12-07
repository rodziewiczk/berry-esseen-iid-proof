module

public import UniformTail.RootBands.Band448
public import UniformTail.RootBands.Band449
public import UniformTail.RootBands.Band450
public import UniformTail.RootBands.Band451
public import UniformTail.RootBands.Band452
public import UniformTail.RootBands.Band453
public import UniformTail.RootBands.Band454
public import UniformTail.RootBands.Band455
public import UniformTail.RootBands.Band456
public import UniformTail.RootBands.Band457
public import UniformTail.RootBands.Band458
public import UniformTail.RootBands.Band459
public import UniformTail.RootBands.Band460
public import UniformTail.RootBands.Band461
public import UniformTail.RootBands.Band462
public import UniformTail.RootBands.Band463
public import UniformTail.RootBands.Band464
public import UniformTail.RootBands.Band465
public import UniformTail.RootBands.Band466
public import UniformTail.RootBands.Band467
public import UniformTail.RootBands.Band468
public import UniformTail.RootBands.Band469
public import UniformTail.RootBands.Band470
public import UniformTail.RootBands.Band471
public import UniformTail.RootBands.Band472
public import UniformTail.RootBands.Band473
public import UniformTail.RootBands.Band474
public import UniformTail.RootBands.Band475
public import UniformTail.RootBands.Band476
public import UniformTail.RootBands.Band477
public import UniformTail.RootBands.Band478
public import UniformTail.RootBands.Band479

@[expose] public section
namespace Sharp.UniformTail.RootBands
set_option maxRecDepth 8192
set_option maxHeartbeats 0

noncomputable def plan14 : BandPlan Fifteen.Seed.band14.val :=
  .replay (by decide +kernel) fun j => match j with
  | ⟨0, _⟩ => Band448.sheet
  | ⟨1, _⟩ => Band449.sheet
  | ⟨2, _⟩ => Band450.sheet
  | ⟨3, _⟩ => Band451.sheet
  | ⟨4, _⟩ => Band452.sheet
  | ⟨5, _⟩ => Band453.sheet
  | ⟨6, _⟩ => Band454.sheet
  | ⟨7, _⟩ => Band455.sheet
  | ⟨8, _⟩ => Band456.sheet
  | ⟨9, _⟩ => Band457.sheet
  | ⟨10, _⟩ => Band458.sheet
  | ⟨11, _⟩ => Band459.sheet
  | ⟨12, _⟩ => Band460.sheet
  | ⟨13, _⟩ => Band461.sheet
  | ⟨14, _⟩ => Band462.sheet
  | ⟨15, _⟩ => Band463.sheet
  | ⟨16, _⟩ => Band464.sheet
  | ⟨17, _⟩ => Band465.sheet
  | ⟨18, _⟩ => Band466.sheet
  | ⟨19, _⟩ => Band467.sheet
  | ⟨20, _⟩ => Band468.sheet
  | ⟨21, _⟩ => Band469.sheet
  | ⟨22, _⟩ => Band470.sheet
  | ⟨23, _⟩ => Band471.sheet
  | ⟨24, _⟩ => Band472.sheet
  | ⟨25, _⟩ => Band473.sheet
  | ⟨26, _⟩ => Band474.sheet
  | ⟨27, _⟩ => Band475.sheet
  | ⟨28, _⟩ => Band476.sheet
  | ⟨29, _⟩ => Band477.sheet
  | ⟨30, _⟩ => Band478.sheet
  | ⟨31, _⟩ => Band479.sheet
  | ⟨j+32, h⟩ => by change j+32 < 32 at h; omega

end Sharp.UniformTail.RootBands
