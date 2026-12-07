module

public import UniformTail.RootBands.Band160
public import UniformTail.RootBands.Band161
public import UniformTail.RootBands.Band162
public import UniformTail.RootBands.Band163
public import UniformTail.RootBands.Band164
public import UniformTail.RootBands.Band165
public import UniformTail.RootBands.Band166
public import UniformTail.RootBands.Band167
public import UniformTail.RootBands.Band168
public import UniformTail.RootBands.Band169
public import UniformTail.RootBands.Band170
public import UniformTail.RootBands.Band171
public import UniformTail.RootBands.Band172
public import UniformTail.RootBands.Band173
public import UniformTail.RootBands.Band174
public import UniformTail.RootBands.Band175
public import UniformTail.RootBands.Band176
public import UniformTail.RootBands.Band177
public import UniformTail.RootBands.Band178
public import UniformTail.RootBands.Band179
public import UniformTail.RootBands.Band180
public import UniformTail.RootBands.Band181
public import UniformTail.RootBands.Band182
public import UniformTail.RootBands.Band183
public import UniformTail.RootBands.Band184
public import UniformTail.RootBands.Band185
public import UniformTail.RootBands.Band186
public import UniformTail.RootBands.Band187
public import UniformTail.RootBands.Band188
public import UniformTail.RootBands.Band189
public import UniformTail.RootBands.Band190
public import UniformTail.RootBands.Band191

@[expose] public section
namespace Sharp.UniformTail.RootBands
set_option maxRecDepth 8192
set_option maxHeartbeats 0

noncomputable def plan05 : BandPlan Fifteen.Seed.band05.val :=
  .replay (by decide +kernel) fun j => match j with
  | ⟨0, _⟩ => Band160.sheet
  | ⟨1, _⟩ => Band161.sheet
  | ⟨2, _⟩ => Band162.sheet
  | ⟨3, _⟩ => Band163.sheet
  | ⟨4, _⟩ => Band164.sheet
  | ⟨5, _⟩ => Band165.sheet
  | ⟨6, _⟩ => Band166.sheet
  | ⟨7, _⟩ => Band167.sheet
  | ⟨8, _⟩ => Band168.sheet
  | ⟨9, _⟩ => Band169.sheet
  | ⟨10, _⟩ => Band170.sheet
  | ⟨11, _⟩ => Band171.sheet
  | ⟨12, _⟩ => Band172.sheet
  | ⟨13, _⟩ => Band173.sheet
  | ⟨14, _⟩ => Band174.sheet
  | ⟨15, _⟩ => Band175.sheet
  | ⟨16, _⟩ => Band176.sheet
  | ⟨17, _⟩ => Band177.sheet
  | ⟨18, _⟩ => Band178.sheet
  | ⟨19, _⟩ => Band179.sheet
  | ⟨20, _⟩ => Band180.sheet
  | ⟨21, _⟩ => Band181.sheet
  | ⟨22, _⟩ => Band182.sheet
  | ⟨23, _⟩ => Band183.sheet
  | ⟨24, _⟩ => Band184.sheet
  | ⟨25, _⟩ => Band185.sheet
  | ⟨26, _⟩ => Band186.sheet
  | ⟨27, _⟩ => Band187.sheet
  | ⟨28, _⟩ => Band188.sheet
  | ⟨29, _⟩ => Band189.sheet
  | ⟨30, _⟩ => Band190.sheet
  | ⟨31, _⟩ => Band191.sheet
  | ⟨j+32, h⟩ => by change j+32 < 32 at h; omega

end Sharp.UniformTail.RootBands
