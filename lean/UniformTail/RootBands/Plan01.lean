module

public import UniformTail.RootBands.Band032
public import UniformTail.RootBands.Band033
public import UniformTail.RootBands.Band034
public import UniformTail.RootBands.Band035
public import UniformTail.RootBands.Band036
public import UniformTail.RootBands.Band037
public import UniformTail.RootBands.Band038
public import UniformTail.RootBands.Band039
public import UniformTail.RootBands.Band040
public import UniformTail.RootBands.Band041
public import UniformTail.RootBands.Band042
public import UniformTail.RootBands.Band043
public import UniformTail.RootBands.Band044
public import UniformTail.RootBands.Band045
public import UniformTail.RootBands.Band046
public import UniformTail.RootBands.Band047
public import UniformTail.RootBands.Band048
public import UniformTail.RootBands.Band049
public import UniformTail.RootBands.Band050
public import UniformTail.RootBands.Band051
public import UniformTail.RootBands.Band052
public import UniformTail.RootBands.Band053
public import UniformTail.RootBands.Band054
public import UniformTail.RootBands.Band055
public import UniformTail.RootBands.Band056
public import UniformTail.RootBands.Band057
public import UniformTail.RootBands.Band058
public import UniformTail.RootBands.Band059
public import UniformTail.RootBands.Band060
public import UniformTail.RootBands.Band061
public import UniformTail.RootBands.Band062
public import UniformTail.RootBands.Band063

@[expose] public section
namespace Sharp.UniformTail.RootBands
set_option maxRecDepth 8192
set_option maxHeartbeats 0

noncomputable def plan01 : BandPlan Fifteen.Seed.band01.val :=
  .replay (by decide +kernel) fun j => match j with
  | ⟨0, _⟩ => Band032.sheet
  | ⟨1, _⟩ => Band033.sheet
  | ⟨2, _⟩ => Band034.sheet
  | ⟨3, _⟩ => Band035.sheet
  | ⟨4, _⟩ => Band036.sheet
  | ⟨5, _⟩ => Band037.sheet
  | ⟨6, _⟩ => Band038.sheet
  | ⟨7, _⟩ => Band039.sheet
  | ⟨8, _⟩ => Band040.sheet
  | ⟨9, _⟩ => Band041.sheet
  | ⟨10, _⟩ => Band042.sheet
  | ⟨11, _⟩ => Band043.sheet
  | ⟨12, _⟩ => Band044.sheet
  | ⟨13, _⟩ => Band045.sheet
  | ⟨14, _⟩ => Band046.sheet
  | ⟨15, _⟩ => Band047.sheet
  | ⟨16, _⟩ => Band048.sheet
  | ⟨17, _⟩ => Band049.sheet
  | ⟨18, _⟩ => Band050.sheet
  | ⟨19, _⟩ => Band051.sheet
  | ⟨20, _⟩ => Band052.sheet
  | ⟨21, _⟩ => Band053.sheet
  | ⟨22, _⟩ => Band054.sheet
  | ⟨23, _⟩ => Band055.sheet
  | ⟨24, _⟩ => Band056.sheet
  | ⟨25, _⟩ => Band057.sheet
  | ⟨26, _⟩ => Band058.sheet
  | ⟨27, _⟩ => Band059.sheet
  | ⟨28, _⟩ => Band060.sheet
  | ⟨29, _⟩ => Band061.sheet
  | ⟨30, _⟩ => Band062.sheet
  | ⟨31, _⟩ => Band063.sheet
  | ⟨j+32, h⟩ => by change j+32 < 32 at h; omega

end Sharp.UniformTail.RootBands
