module

public import Eighteen.Cover.Strip405

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip405Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(27/56), (29/60)⟩, ⟨0, (1/2)⟩, strip405From0.certified 0 (by decide +kernel)⟩

def strip405Cell1 : CountRectangle :=
  ⟨1, 9, ⟨(27/56), (29/60)⟩, ⟨(-1/2), 0⟩, strip405From0.certified 1 (by decide +kernel)⟩

def strip405Box0 : CountCover :=
  ⟨⟨⟨(27/56), (29/60)⟩, ⟨(-14551/25000), (26471/50000)⟩, (23/6250), (19949/20000), (59/200), (26429/100000), (173/50000), (23/6250), (100166774781/100000000000), ⟨(4996810207/10000000000), (4999266613/10000000000)⟩, ⟨(-72744328485763/250000000000000), (132335586512723/500000000000000)⟩⟩,
   [⟨⟨(27/56), (29/60)⟩, [strip405Cell0, strip405Cell1]⟩]⟩

theorem strip405Box0_checked : strip405Box0.check 18 = true := by decide +kernel

def strip405Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip405Box0, strip405Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
