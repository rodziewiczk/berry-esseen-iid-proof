module

public import UniformTail.RootBands.Band320
public import UniformTail.RootBands.Band321
public import UniformTail.RootBands.Band322
public import UniformTail.RootBands.Band323
public import UniformTail.RootBands.Band324
public import UniformTail.RootBands.Band325
public import UniformTail.RootBands.Band326
public import UniformTail.RootBands.Band327
public import UniformTail.RootBands.Band328
public import UniformTail.RootBands.Band329
public import UniformTail.RootBands.Band330
public import UniformTail.RootBands.Band331
public import UniformTail.RootBands.Band332
public import UniformTail.RootBands.Band333
public import UniformTail.RootBands.Band334
public import UniformTail.RootBands.Band335
public import UniformTail.RootBands.Band336
public import UniformTail.RootBands.Band337
public import UniformTail.RootBands.Band338
public import UniformTail.RootBands.Band339
public import UniformTail.RootBands.Band340
public import UniformTail.RootBands.Band341
public import UniformTail.RootBands.Band342
public import UniformTail.RootBands.Band343
public import UniformTail.RootBands.Band344
public import UniformTail.RootBands.Band345
public import UniformTail.RootBands.Band346
public import UniformTail.RootBands.Band347
public import UniformTail.RootBands.Band348
public import UniformTail.RootBands.Band349
public import UniformTail.RootBands.Band350
public import UniformTail.RootBands.Band351

@[expose] public section
namespace Sharp.UniformTail.RootBands
set_option maxRecDepth 8192
set_option maxHeartbeats 0

noncomputable def plan10 : BandPlan Fifteen.Seed.band10.val :=
  .replay (by decide +kernel) fun j => match j with
  | ⟨0, _⟩ => Band320.sheet
  | ⟨1, _⟩ => Band321.sheet
  | ⟨2, _⟩ => Band322.sheet
  | ⟨3, _⟩ => Band323.sheet
  | ⟨4, _⟩ => Band324.sheet
  | ⟨5, _⟩ => Band325.sheet
  | ⟨6, _⟩ => Band326.sheet
  | ⟨7, _⟩ => Band327.sheet
  | ⟨8, _⟩ => Band328.sheet
  | ⟨9, _⟩ => Band329.sheet
  | ⟨10, _⟩ => Band330.sheet
  | ⟨11, _⟩ => Band331.sheet
  | ⟨12, _⟩ => Band332.sheet
  | ⟨13, _⟩ => Band333.sheet
  | ⟨14, _⟩ => Band334.sheet
  | ⟨15, _⟩ => Band335.sheet
  | ⟨16, _⟩ => Band336.sheet
  | ⟨17, _⟩ => Band337.sheet
  | ⟨18, _⟩ => Band338.sheet
  | ⟨19, _⟩ => Band339.sheet
  | ⟨20, _⟩ => Band340.sheet
  | ⟨21, _⟩ => Band341.sheet
  | ⟨22, _⟩ => Band342.sheet
  | ⟨23, _⟩ => Band343.sheet
  | ⟨24, _⟩ => Band344.sheet
  | ⟨25, _⟩ => Band345.sheet
  | ⟨26, _⟩ => Band346.sheet
  | ⟨27, _⟩ => Band347.sheet
  | ⟨28, _⟩ => Band348.sheet
  | ⟨29, _⟩ => Band349.sheet
  | ⟨30, _⟩ => Band350.sheet
  | ⟨31, _⟩ => Band351.sheet
  | ⟨j+32, h⟩ => by change j+32 < 32 at h; omega

end Sharp.UniformTail.RootBands
