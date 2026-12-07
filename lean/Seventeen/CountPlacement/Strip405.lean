module

public import Seventeen.Cover.Strip405

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip405Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(27/56), (29/60)⟩, ⟨(-1/2), 0⟩, strip405From0.certified 0 (by decide +kernel)⟩

def strip405Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(27/56), (29/60)⟩, ⟨0, (1/2)⟩, strip405From0.certified 1 (by decide +kernel)⟩

def strip405Box0 : CountCover :=
  ⟨⟨⟨(27/56), (29/60)⟩, ⟨(-58957/100000), (6703/12500)⟩, (237/50000), (19931/20000), (29687/100000), (6691/25000), (443/100000), (237/50000), (100166774781/100000000000), ⟨(4996810207/10000000000), (2500005229/5000000000)⟩, ⟨(-147392808286153/500000000000000), (16757535049987/62500000000000)⟩⟩,
   [⟨⟨(27/56), (29/60)⟩, [strip405Cell0, strip405Cell1]⟩]⟩

theorem strip405Box0_checked : strip405Box0.check 17 = true := by decide +kernel

def strip405Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip405Box0, strip405Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
