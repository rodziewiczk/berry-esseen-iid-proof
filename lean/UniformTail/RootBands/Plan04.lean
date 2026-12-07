module

public import UniformTail.RootBands.Band128
public import UniformTail.RootBands.Band129
public import UniformTail.RootBands.Band130
public import UniformTail.RootBands.Band131
public import UniformTail.RootBands.Band132
public import UniformTail.RootBands.Band133
public import UniformTail.RootBands.Band134
public import UniformTail.RootBands.Band135
public import UniformTail.RootBands.Band136
public import UniformTail.RootBands.Band137
public import UniformTail.RootBands.Band138
public import UniformTail.RootBands.Band139
public import UniformTail.RootBands.Band140
public import UniformTail.RootBands.Band141
public import UniformTail.RootBands.Band142
public import UniformTail.RootBands.Band143
public import UniformTail.RootBands.Band144
public import UniformTail.RootBands.Band145
public import UniformTail.RootBands.Band146
public import UniformTail.RootBands.Band147
public import UniformTail.RootBands.Band148
public import UniformTail.RootBands.Band149
public import UniformTail.RootBands.Band150
public import UniformTail.RootBands.Band151
public import UniformTail.RootBands.Band152
public import UniformTail.RootBands.Band153
public import UniformTail.RootBands.Band154
public import UniformTail.RootBands.Band155
public import UniformTail.RootBands.Band156
public import UniformTail.RootBands.Band157
public import UniformTail.RootBands.Band158
public import UniformTail.RootBands.Band159

@[expose] public section
namespace Sharp.UniformTail.RootBands
set_option maxRecDepth 8192
set_option maxHeartbeats 0

noncomputable def plan04 : BandPlan Fifteen.Seed.band04.val :=
  .replay (by decide +kernel) fun j => match j with
  | ⟨0, _⟩ => Band128.sheet
  | ⟨1, _⟩ => Band129.sheet
  | ⟨2, _⟩ => Band130.sheet
  | ⟨3, _⟩ => Band131.sheet
  | ⟨4, _⟩ => Band132.sheet
  | ⟨5, _⟩ => Band133.sheet
  | ⟨6, _⟩ => Band134.sheet
  | ⟨7, _⟩ => Band135.sheet
  | ⟨8, _⟩ => Band136.sheet
  | ⟨9, _⟩ => Band137.sheet
  | ⟨10, _⟩ => Band138.sheet
  | ⟨11, _⟩ => Band139.sheet
  | ⟨12, _⟩ => Band140.sheet
  | ⟨13, _⟩ => Band141.sheet
  | ⟨14, _⟩ => Band142.sheet
  | ⟨15, _⟩ => Band143.sheet
  | ⟨16, _⟩ => Band144.sheet
  | ⟨17, _⟩ => Band145.sheet
  | ⟨18, _⟩ => Band146.sheet
  | ⟨19, _⟩ => Band147.sheet
  | ⟨20, _⟩ => Band148.sheet
  | ⟨21, _⟩ => Band149.sheet
  | ⟨22, _⟩ => Band150.sheet
  | ⟨23, _⟩ => Band151.sheet
  | ⟨24, _⟩ => Band152.sheet
  | ⟨25, _⟩ => Band153.sheet
  | ⟨26, _⟩ => Band154.sheet
  | ⟨27, _⟩ => Band155.sheet
  | ⟨28, _⟩ => Band156.sheet
  | ⟨29, _⟩ => Band157.sheet
  | ⟨30, _⟩ => Band158.sheet
  | ⟨31, _⟩ => Band159.sheet
  | ⟨j+32, h⟩ => by change j+32 < 32 at h; omega

end Sharp.UniformTail.RootBands
