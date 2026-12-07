module

public import UniformTail.RootBands.Band096
public import UniformTail.RootBands.Band097
public import UniformTail.RootBands.Band098
public import UniformTail.RootBands.Band099
public import UniformTail.RootBands.Band100
public import UniformTail.RootBands.Band101
public import UniformTail.RootBands.Band102
public import UniformTail.RootBands.Band103
public import UniformTail.RootBands.Band104
public import UniformTail.RootBands.Band105
public import UniformTail.RootBands.Band106
public import UniformTail.RootBands.Band107
public import UniformTail.RootBands.Band108
public import UniformTail.RootBands.Band109
public import UniformTail.RootBands.Band110
public import UniformTail.RootBands.Band111
public import UniformTail.RootBands.Band112
public import UniformTail.RootBands.Band113
public import UniformTail.RootBands.Band114
public import UniformTail.RootBands.Band115
public import UniformTail.RootBands.Band116
public import UniformTail.RootBands.Band117
public import UniformTail.RootBands.Band118
public import UniformTail.RootBands.Band119
public import UniformTail.RootBands.Band120
public import UniformTail.RootBands.Band121
public import UniformTail.RootBands.Band122
public import UniformTail.RootBands.Band123
public import UniformTail.RootBands.Band124
public import UniformTail.RootBands.Band125
public import UniformTail.RootBands.Band126
public import UniformTail.RootBands.Band127

@[expose] public section
namespace Sharp.UniformTail.RootBands
set_option maxRecDepth 8192
set_option maxHeartbeats 0

noncomputable def plan03 : BandPlan Fifteen.Seed.band03.val :=
  .replay (by decide +kernel) fun j => match j with
  | ⟨0, _⟩ => Band096.sheet
  | ⟨1, _⟩ => Band097.sheet
  | ⟨2, _⟩ => Band098.sheet
  | ⟨3, _⟩ => Band099.sheet
  | ⟨4, _⟩ => Band100.sheet
  | ⟨5, _⟩ => Band101.sheet
  | ⟨6, _⟩ => Band102.sheet
  | ⟨7, _⟩ => Band103.sheet
  | ⟨8, _⟩ => Band104.sheet
  | ⟨9, _⟩ => Band105.sheet
  | ⟨10, _⟩ => Band106.sheet
  | ⟨11, _⟩ => Band107.sheet
  | ⟨12, _⟩ => Band108.sheet
  | ⟨13, _⟩ => Band109.sheet
  | ⟨14, _⟩ => Band110.sheet
  | ⟨15, _⟩ => Band111.sheet
  | ⟨16, _⟩ => Band112.sheet
  | ⟨17, _⟩ => Band113.sheet
  | ⟨18, _⟩ => Band114.sheet
  | ⟨19, _⟩ => Band115.sheet
  | ⟨20, _⟩ => Band116.sheet
  | ⟨21, _⟩ => Band117.sheet
  | ⟨22, _⟩ => Band118.sheet
  | ⟨23, _⟩ => Band119.sheet
  | ⟨24, _⟩ => Band120.sheet
  | ⟨25, _⟩ => Band121.sheet
  | ⟨26, _⟩ => Band122.sheet
  | ⟨27, _⟩ => Band123.sheet
  | ⟨28, _⟩ => Band124.sheet
  | ⟨29, _⟩ => Band125.sheet
  | ⟨30, _⟩ => Band126.sheet
  | ⟨31, _⟩ => Band127.sheet
  | ⟨j+32, h⟩ => by change j+32 < 32 at h; omega

end Sharp.UniformTail.RootBands
