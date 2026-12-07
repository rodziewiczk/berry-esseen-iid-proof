module

public import UniformTail.RootBands.Band224
public import UniformTail.RootBands.Band225
public import UniformTail.RootBands.Band226
public import UniformTail.RootBands.Band227
public import UniformTail.RootBands.Band228
public import UniformTail.RootBands.Band229
public import UniformTail.RootBands.Band230
public import UniformTail.RootBands.Band231
public import UniformTail.RootBands.Band232
public import UniformTail.RootBands.Band233
public import UniformTail.RootBands.Band234
public import UniformTail.RootBands.Band235
public import UniformTail.RootBands.Band236
public import UniformTail.RootBands.Band237
public import UniformTail.RootBands.Band238
public import UniformTail.RootBands.Band239
public import UniformTail.RootBands.Band240
public import UniformTail.RootBands.Band241
public import UniformTail.RootBands.Band242
public import UniformTail.RootBands.Band243
public import UniformTail.RootBands.Band244
public import UniformTail.RootBands.Band245
public import UniformTail.RootBands.Band246
public import UniformTail.RootBands.Band247
public import UniformTail.RootBands.Band248
public import UniformTail.RootBands.Band249
public import UniformTail.RootBands.Band250
public import UniformTail.RootBands.Band251
public import UniformTail.RootBands.Band252
public import UniformTail.RootBands.Band253
public import UniformTail.RootBands.Band254
public import UniformTail.RootBands.Band255

@[expose] public section
namespace Sharp.UniformTail.RootBands
set_option maxRecDepth 8192
set_option maxHeartbeats 0

noncomputable def plan07 : BandPlan Fifteen.Seed.band07.val :=
  .replay (by decide +kernel) fun j => match j with
  | ⟨0, _⟩ => Band224.sheet
  | ⟨1, _⟩ => Band225.sheet
  | ⟨2, _⟩ => Band226.sheet
  | ⟨3, _⟩ => Band227.sheet
  | ⟨4, _⟩ => Band228.sheet
  | ⟨5, _⟩ => Band229.sheet
  | ⟨6, _⟩ => Band230.sheet
  | ⟨7, _⟩ => Band231.sheet
  | ⟨8, _⟩ => Band232.sheet
  | ⟨9, _⟩ => Band233.sheet
  | ⟨10, _⟩ => Band234.sheet
  | ⟨11, _⟩ => Band235.sheet
  | ⟨12, _⟩ => Band236.sheet
  | ⟨13, _⟩ => Band237.sheet
  | ⟨14, _⟩ => Band238.sheet
  | ⟨15, _⟩ => Band239.sheet
  | ⟨16, _⟩ => Band240.sheet
  | ⟨17, _⟩ => Band241.sheet
  | ⟨18, _⟩ => Band242.sheet
  | ⟨19, _⟩ => Band243.sheet
  | ⟨20, _⟩ => Band244.sheet
  | ⟨21, _⟩ => Band245.sheet
  | ⟨22, _⟩ => Band246.sheet
  | ⟨23, _⟩ => Band247.sheet
  | ⟨24, _⟩ => Band248.sheet
  | ⟨25, _⟩ => Band249.sheet
  | ⟨26, _⟩ => Band250.sheet
  | ⟨27, _⟩ => Band251.sheet
  | ⟨28, _⟩ => Band252.sheet
  | ⟨29, _⟩ => Band253.sheet
  | ⟨30, _⟩ => Band254.sheet
  | ⟨31, _⟩ => Band255.sheet
  | ⟨j+32, h⟩ => by change j+32 < 32 at h; omega

end Sharp.UniformTail.RootBands
