module

public import UniformTail.RootBands.Band288
public import UniformTail.RootBands.Band289
public import UniformTail.RootBands.Band290
public import UniformTail.RootBands.Band291
public import UniformTail.RootBands.Band292
public import UniformTail.RootBands.Band293
public import UniformTail.RootBands.Band294
public import UniformTail.RootBands.Band295
public import UniformTail.RootBands.Band296
public import UniformTail.RootBands.Band297
public import UniformTail.RootBands.Band298
public import UniformTail.RootBands.Band299
public import UniformTail.RootBands.Band300
public import UniformTail.RootBands.Band301
public import UniformTail.RootBands.Band302
public import UniformTail.RootBands.Band303
public import UniformTail.RootBands.Band304
public import UniformTail.RootBands.Band305
public import UniformTail.RootBands.Band306
public import UniformTail.RootBands.Band307
public import UniformTail.RootBands.Band308
public import UniformTail.RootBands.Band309
public import UniformTail.RootBands.Band310
public import UniformTail.RootBands.Band311
public import UniformTail.RootBands.Band312
public import UniformTail.RootBands.Band313
public import UniformTail.RootBands.Band314
public import UniformTail.RootBands.Band315
public import UniformTail.RootBands.Band316
public import UniformTail.RootBands.Band317
public import UniformTail.RootBands.Band318
public import UniformTail.RootBands.Band319

@[expose] public section
namespace Sharp.UniformTail.RootBands
set_option maxRecDepth 8192
set_option maxHeartbeats 0

noncomputable def plan09 : BandPlan Fifteen.Seed.band09.val :=
  .replay (by decide +kernel) fun j => match j with
  | ⟨0, _⟩ => Band288.sheet
  | ⟨1, _⟩ => Band289.sheet
  | ⟨2, _⟩ => Band290.sheet
  | ⟨3, _⟩ => Band291.sheet
  | ⟨4, _⟩ => Band292.sheet
  | ⟨5, _⟩ => Band293.sheet
  | ⟨6, _⟩ => Band294.sheet
  | ⟨7, _⟩ => Band295.sheet
  | ⟨8, _⟩ => Band296.sheet
  | ⟨9, _⟩ => Band297.sheet
  | ⟨10, _⟩ => Band298.sheet
  | ⟨11, _⟩ => Band299.sheet
  | ⟨12, _⟩ => Band300.sheet
  | ⟨13, _⟩ => Band301.sheet
  | ⟨14, _⟩ => Band302.sheet
  | ⟨15, _⟩ => Band303.sheet
  | ⟨16, _⟩ => Band304.sheet
  | ⟨17, _⟩ => Band305.sheet
  | ⟨18, _⟩ => Band306.sheet
  | ⟨19, _⟩ => Band307.sheet
  | ⟨20, _⟩ => Band308.sheet
  | ⟨21, _⟩ => Band309.sheet
  | ⟨22, _⟩ => Band310.sheet
  | ⟨23, _⟩ => Band311.sheet
  | ⟨24, _⟩ => Band312.sheet
  | ⟨25, _⟩ => Band313.sheet
  | ⟨26, _⟩ => Band314.sheet
  | ⟨27, _⟩ => Band315.sheet
  | ⟨28, _⟩ => Band316.sheet
  | ⟨29, _⟩ => Band317.sheet
  | ⟨30, _⟩ => Band318.sheet
  | ⟨31, _⟩ => Band319.sheet
  | ⟨j+32, h⟩ => by change j+32 < 32 at h; omega

end Sharp.UniformTail.RootBands
