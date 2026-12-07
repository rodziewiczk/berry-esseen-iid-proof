module

public import UniformTail.RootBands.Band384
public import UniformTail.RootBands.Band385
public import UniformTail.RootBands.Band386
public import UniformTail.RootBands.Band387
public import UniformTail.RootBands.Band388
public import UniformTail.RootBands.Band389
public import UniformTail.RootBands.Band390
public import UniformTail.RootBands.Band391
public import UniformTail.RootBands.Band392
public import UniformTail.RootBands.Band393
public import UniformTail.RootBands.Band394
public import UniformTail.RootBands.Band395
public import UniformTail.RootBands.Band396
public import UniformTail.RootBands.Band397
public import UniformTail.RootBands.Band398
public import UniformTail.RootBands.Band399
public import UniformTail.RootBands.Band400
public import UniformTail.RootBands.Band401
public import UniformTail.RootBands.Band402
public import UniformTail.RootBands.Band403
public import UniformTail.RootBands.Band404
public import UniformTail.RootBands.Band405
public import UniformTail.RootBands.Band406
public import UniformTail.RootBands.Band407
public import UniformTail.RootBands.Band408
public import UniformTail.RootBands.Band409
public import UniformTail.RootBands.Band410
public import UniformTail.RootBands.Band411
public import UniformTail.RootBands.Band412
public import UniformTail.RootBands.Band413
public import UniformTail.RootBands.Band414
public import UniformTail.RootBands.Band415

@[expose] public section
namespace Sharp.UniformTail.RootBands
set_option maxRecDepth 8192
set_option maxHeartbeats 0

noncomputable def plan12 : BandPlan Fifteen.Seed.band12.val :=
  .replay (by decide +kernel) fun j => match j with
  | ⟨0, _⟩ => Band384.sheet
  | ⟨1, _⟩ => Band385.sheet
  | ⟨2, _⟩ => Band386.sheet
  | ⟨3, _⟩ => Band387.sheet
  | ⟨4, _⟩ => Band388.sheet
  | ⟨5, _⟩ => Band389.sheet
  | ⟨6, _⟩ => Band390.sheet
  | ⟨7, _⟩ => Band391.sheet
  | ⟨8, _⟩ => Band392.sheet
  | ⟨9, _⟩ => Band393.sheet
  | ⟨10, _⟩ => Band394.sheet
  | ⟨11, _⟩ => Band395.sheet
  | ⟨12, _⟩ => Band396.sheet
  | ⟨13, _⟩ => Band397.sheet
  | ⟨14, _⟩ => Band398.sheet
  | ⟨15, _⟩ => Band399.sheet
  | ⟨16, _⟩ => Band400.sheet
  | ⟨17, _⟩ => Band401.sheet
  | ⟨18, _⟩ => Band402.sheet
  | ⟨19, _⟩ => Band403.sheet
  | ⟨20, _⟩ => Band404.sheet
  | ⟨21, _⟩ => Band405.sheet
  | ⟨22, _⟩ => Band406.sheet
  | ⟨23, _⟩ => Band407.sheet
  | ⟨24, _⟩ => Band408.sheet
  | ⟨25, _⟩ => Band409.sheet
  | ⟨26, _⟩ => Band410.sheet
  | ⟨27, _⟩ => Band411.sheet
  | ⟨28, _⟩ => Band412.sheet
  | ⟨29, _⟩ => Band413.sheet
  | ⟨30, _⟩ => Band414.sheet
  | ⟨31, _⟩ => Band415.sheet
  | ⟨j+32, h⟩ => by change j+32 < 32 at h; omega

end Sharp.UniformTail.RootBands
