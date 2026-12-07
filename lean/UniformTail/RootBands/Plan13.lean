module

public import UniformTail.RootBands.Band416
public import UniformTail.RootBands.Band417
public import UniformTail.RootBands.Band418
public import UniformTail.RootBands.Band419
public import UniformTail.RootBands.Band420
public import UniformTail.RootBands.Band421
public import UniformTail.RootBands.Band422
public import UniformTail.RootBands.Band423
public import UniformTail.RootBands.Band424
public import UniformTail.RootBands.Band425
public import UniformTail.RootBands.Band426
public import UniformTail.RootBands.Band427
public import UniformTail.RootBands.Band428
public import UniformTail.RootBands.Band429
public import UniformTail.RootBands.Band430
public import UniformTail.RootBands.Band431
public import UniformTail.RootBands.Band432
public import UniformTail.RootBands.Band433
public import UniformTail.RootBands.Band434
public import UniformTail.RootBands.Band435
public import UniformTail.RootBands.Band436
public import UniformTail.RootBands.Band437
public import UniformTail.RootBands.Band438
public import UniformTail.RootBands.Band439
public import UniformTail.RootBands.Band440
public import UniformTail.RootBands.Band441
public import UniformTail.RootBands.Band442
public import UniformTail.RootBands.Band443
public import UniformTail.RootBands.Band444
public import UniformTail.RootBands.Band445
public import UniformTail.RootBands.Band446
public import UniformTail.RootBands.Band447

@[expose] public section
namespace Sharp.UniformTail.RootBands
set_option maxRecDepth 8192
set_option maxHeartbeats 0

noncomputable def plan13 : BandPlan Fifteen.Seed.band13.val :=
  .replay (by decide +kernel) fun j => match j with
  | ⟨0, _⟩ => Band416.sheet
  | ⟨1, _⟩ => Band417.sheet
  | ⟨2, _⟩ => Band418.sheet
  | ⟨3, _⟩ => Band419.sheet
  | ⟨4, _⟩ => Band420.sheet
  | ⟨5, _⟩ => Band421.sheet
  | ⟨6, _⟩ => Band422.sheet
  | ⟨7, _⟩ => Band423.sheet
  | ⟨8, _⟩ => Band424.sheet
  | ⟨9, _⟩ => Band425.sheet
  | ⟨10, _⟩ => Band426.sheet
  | ⟨11, _⟩ => Band427.sheet
  | ⟨12, _⟩ => Band428.sheet
  | ⟨13, _⟩ => Band429.sheet
  | ⟨14, _⟩ => Band430.sheet
  | ⟨15, _⟩ => Band431.sheet
  | ⟨16, _⟩ => Band432.sheet
  | ⟨17, _⟩ => Band433.sheet
  | ⟨18, _⟩ => Band434.sheet
  | ⟨19, _⟩ => Band435.sheet
  | ⟨20, _⟩ => Band436.sheet
  | ⟨21, _⟩ => Band437.sheet
  | ⟨22, _⟩ => Band438.sheet
  | ⟨23, _⟩ => Band439.sheet
  | ⟨24, _⟩ => Band440.sheet
  | ⟨25, _⟩ => Band441.sheet
  | ⟨26, _⟩ => Band442.sheet
  | ⟨27, _⟩ => Band443.sheet
  | ⟨28, _⟩ => Band444.sheet
  | ⟨29, _⟩ => Band445.sheet
  | ⟨30, _⟩ => Band446.sheet
  | ⟨31, _⟩ => Band447.sheet
  | ⟨j+32, h⟩ => by change j+32 < 32 at h; omega

end Sharp.UniformTail.RootBands
