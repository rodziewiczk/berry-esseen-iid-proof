module

public import UniformTail.RootBands.Band064
public import UniformTail.RootBands.Band065
public import UniformTail.RootBands.Band066
public import UniformTail.RootBands.Band067
public import UniformTail.RootBands.Band068
public import UniformTail.RootBands.Band069
public import UniformTail.RootBands.Band070
public import UniformTail.RootBands.Band071
public import UniformTail.RootBands.Band072
public import UniformTail.RootBands.Band073
public import UniformTail.RootBands.Band074
public import UniformTail.RootBands.Band075
public import UniformTail.RootBands.Band076
public import UniformTail.RootBands.Band077
public import UniformTail.RootBands.Band078
public import UniformTail.RootBands.Band079
public import UniformTail.RootBands.Band080
public import UniformTail.RootBands.Band081
public import UniformTail.RootBands.Band082
public import UniformTail.RootBands.Band083
public import UniformTail.RootBands.Band084
public import UniformTail.RootBands.Band085
public import UniformTail.RootBands.Band086
public import UniformTail.RootBands.Band087
public import UniformTail.RootBands.Band088
public import UniformTail.RootBands.Band089
public import UniformTail.RootBands.Band090
public import UniformTail.RootBands.Band091
public import UniformTail.RootBands.Band092
public import UniformTail.RootBands.Band093
public import UniformTail.RootBands.Band094
public import UniformTail.RootBands.Band095

@[expose] public section
namespace Sharp.UniformTail.RootBands
set_option maxRecDepth 8192
set_option maxHeartbeats 0

noncomputable def plan02 : BandPlan Fifteen.Seed.band02.val :=
  .replay (by decide +kernel) fun j => match j with
  | ⟨0, _⟩ => Band064.sheet
  | ⟨1, _⟩ => Band065.sheet
  | ⟨2, _⟩ => Band066.sheet
  | ⟨3, _⟩ => Band067.sheet
  | ⟨4, _⟩ => Band068.sheet
  | ⟨5, _⟩ => Band069.sheet
  | ⟨6, _⟩ => Band070.sheet
  | ⟨7, _⟩ => Band071.sheet
  | ⟨8, _⟩ => Band072.sheet
  | ⟨9, _⟩ => Band073.sheet
  | ⟨10, _⟩ => Band074.sheet
  | ⟨11, _⟩ => Band075.sheet
  | ⟨12, _⟩ => Band076.sheet
  | ⟨13, _⟩ => Band077.sheet
  | ⟨14, _⟩ => Band078.sheet
  | ⟨15, _⟩ => Band079.sheet
  | ⟨16, _⟩ => Band080.sheet
  | ⟨17, _⟩ => Band081.sheet
  | ⟨18, _⟩ => Band082.sheet
  | ⟨19, _⟩ => Band083.sheet
  | ⟨20, _⟩ => Band084.sheet
  | ⟨21, _⟩ => Band085.sheet
  | ⟨22, _⟩ => Band086.sheet
  | ⟨23, _⟩ => Band087.sheet
  | ⟨24, _⟩ => Band088.sheet
  | ⟨25, _⟩ => Band089.sheet
  | ⟨26, _⟩ => Band090.sheet
  | ⟨27, _⟩ => Band091.sheet
  | ⟨28, _⟩ => Band092.sheet
  | ⟨29, _⟩ => Band093.sheet
  | ⟨30, _⟩ => Band094.sheet
  | ⟨31, _⟩ => Band095.sheet
  | ⟨j+32, h⟩ => by change j+32 < 32 at h; omega

end Sharp.UniformTail.RootBands
