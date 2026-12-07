module

public import UniformTail.RootBands.Band256
public import UniformTail.RootBands.Band257
public import UniformTail.RootBands.Band258
public import UniformTail.RootBands.Band259
public import UniformTail.RootBands.Band260
public import UniformTail.RootBands.Band261
public import UniformTail.RootBands.Band262
public import UniformTail.RootBands.Band263
public import UniformTail.RootBands.Band264
public import UniformTail.RootBands.Band265
public import UniformTail.RootBands.Band266
public import UniformTail.RootBands.Band267
public import UniformTail.RootBands.Band268
public import UniformTail.RootBands.Band269
public import UniformTail.RootBands.Band270
public import UniformTail.RootBands.Band271
public import UniformTail.RootBands.Band272
public import UniformTail.RootBands.Band273
public import UniformTail.RootBands.Band274
public import UniformTail.RootBands.Band275
public import UniformTail.RootBands.Band276
public import UniformTail.RootBands.Band277
public import UniformTail.RootBands.Band278
public import UniformTail.RootBands.Band279
public import UniformTail.RootBands.Band280
public import UniformTail.RootBands.Band281
public import UniformTail.RootBands.Band282
public import UniformTail.RootBands.Band283
public import UniformTail.RootBands.Band284
public import UniformTail.RootBands.Band285
public import UniformTail.RootBands.Band286
public import UniformTail.RootBands.Band287

@[expose] public section
namespace Sharp.UniformTail.RootBands
set_option maxRecDepth 8192
set_option maxHeartbeats 0

noncomputable def plan08 : BandPlan Fifteen.Seed.band08.val :=
  .replay (by decide +kernel) fun j => match j with
  | ⟨0, _⟩ => Band256.sheet
  | ⟨1, _⟩ => Band257.sheet
  | ⟨2, _⟩ => Band258.sheet
  | ⟨3, _⟩ => Band259.sheet
  | ⟨4, _⟩ => Band260.sheet
  | ⟨5, _⟩ => Band261.sheet
  | ⟨6, _⟩ => Band262.sheet
  | ⟨7, _⟩ => Band263.sheet
  | ⟨8, _⟩ => Band264.sheet
  | ⟨9, _⟩ => Band265.sheet
  | ⟨10, _⟩ => Band266.sheet
  | ⟨11, _⟩ => Band267.sheet
  | ⟨12, _⟩ => Band268.sheet
  | ⟨13, _⟩ => Band269.sheet
  | ⟨14, _⟩ => Band270.sheet
  | ⟨15, _⟩ => Band271.sheet
  | ⟨16, _⟩ => Band272.sheet
  | ⟨17, _⟩ => Band273.sheet
  | ⟨18, _⟩ => Band274.sheet
  | ⟨19, _⟩ => Band275.sheet
  | ⟨20, _⟩ => Band276.sheet
  | ⟨21, _⟩ => Band277.sheet
  | ⟨22, _⟩ => Band278.sheet
  | ⟨23, _⟩ => Band279.sheet
  | ⟨24, _⟩ => Band280.sheet
  | ⟨25, _⟩ => Band281.sheet
  | ⟨26, _⟩ => Band282.sheet
  | ⟨27, _⟩ => Band283.sheet
  | ⟨28, _⟩ => Band284.sheet
  | ⟨29, _⟩ => Band285.sheet
  | ⟨30, _⟩ => Band286.sheet
  | ⟨31, _⟩ => Band287.sheet
  | ⟨j+32, h⟩ => by change j+32 < 32 at h; omega

end Sharp.UniformTail.RootBands
