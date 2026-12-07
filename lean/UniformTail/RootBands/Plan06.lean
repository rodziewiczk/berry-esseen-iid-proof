module

public import UniformTail.RootBands.Band192
public import UniformTail.RootBands.Band193
public import UniformTail.RootBands.Band194
public import UniformTail.RootBands.Band195
public import UniformTail.RootBands.Band196
public import UniformTail.RootBands.Band197
public import UniformTail.RootBands.Band198
public import UniformTail.RootBands.Band199
public import UniformTail.RootBands.Band200
public import UniformTail.RootBands.Band201
public import UniformTail.RootBands.Band202
public import UniformTail.RootBands.Band203
public import UniformTail.RootBands.Band204
public import UniformTail.RootBands.Band205
public import UniformTail.RootBands.Band206
public import UniformTail.RootBands.Band207
public import UniformTail.RootBands.Band208
public import UniformTail.RootBands.Band209
public import UniformTail.RootBands.Band210
public import UniformTail.RootBands.Band211
public import UniformTail.RootBands.Band212
public import UniformTail.RootBands.Band213
public import UniformTail.RootBands.Band214
public import UniformTail.RootBands.Band215
public import UniformTail.RootBands.Band216
public import UniformTail.RootBands.Band217
public import UniformTail.RootBands.Band218
public import UniformTail.RootBands.Band219
public import UniformTail.RootBands.Band220
public import UniformTail.RootBands.Band221
public import UniformTail.RootBands.Band222
public import UniformTail.RootBands.Band223

@[expose] public section
namespace Sharp.UniformTail.RootBands
set_option maxRecDepth 8192
set_option maxHeartbeats 0

noncomputable def plan06 : BandPlan Fifteen.Seed.band06.val :=
  .replay (by decide +kernel) fun j => match j with
  | ⟨0, _⟩ => Band192.sheet
  | ⟨1, _⟩ => Band193.sheet
  | ⟨2, _⟩ => Band194.sheet
  | ⟨3, _⟩ => Band195.sheet
  | ⟨4, _⟩ => Band196.sheet
  | ⟨5, _⟩ => Band197.sheet
  | ⟨6, _⟩ => Band198.sheet
  | ⟨7, _⟩ => Band199.sheet
  | ⟨8, _⟩ => Band200.sheet
  | ⟨9, _⟩ => Band201.sheet
  | ⟨10, _⟩ => Band202.sheet
  | ⟨11, _⟩ => Band203.sheet
  | ⟨12, _⟩ => Band204.sheet
  | ⟨13, _⟩ => Band205.sheet
  | ⟨14, _⟩ => Band206.sheet
  | ⟨15, _⟩ => Band207.sheet
  | ⟨16, _⟩ => Band208.sheet
  | ⟨17, _⟩ => Band209.sheet
  | ⟨18, _⟩ => Band210.sheet
  | ⟨19, _⟩ => Band211.sheet
  | ⟨20, _⟩ => Band212.sheet
  | ⟨21, _⟩ => Band213.sheet
  | ⟨22, _⟩ => Band214.sheet
  | ⟨23, _⟩ => Band215.sheet
  | ⟨24, _⟩ => Band216.sheet
  | ⟨25, _⟩ => Band217.sheet
  | ⟨26, _⟩ => Band218.sheet
  | ⟨27, _⟩ => Band219.sheet
  | ⟨28, _⟩ => Band220.sheet
  | ⟨29, _⟩ => Band221.sheet
  | ⟨30, _⟩ => Band222.sheet
  | ⟨31, _⟩ => Band223.sheet
  | ⟨j+32, h⟩ => by change j+32 < 32 at h; omega

end Sharp.UniformTail.RootBands
