module

public import Step15.Cover.Strip405

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip405Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(27/56), (29/60)⟩, ⟨(-1/2), 0⟩, strip405From0.certified 0 (by decide +kernel)⟩

def strip405Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(27/56), (29/60)⟩, ⟨0, (1/2)⟩, strip405From0.certified 1 (by decide +kernel)⟩

def strip405Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(27/56), (29/60)⟩, ⟨(-1/2), 0⟩, strip405From0.certified 2 (by decide +kernel)⟩

def strip405Box0 : CountCover :=
  ⟨⟨⟨(27/56), (29/60)⟩, ⟨(-61053/100000), (55533/100000)⟩, (29/4000), (24853/25000), (30207/100000), (27573/100000), (67/10000), (29/4000), (100166774781/100000000000), ⟨(4996810207/10000000000), (2501027567/5000000000)⟩, ⟨(-152695236048051/500000000000000), (138889563878211/500000000000000)⟩⟩,
   [⟨⟨(27/56), (29/60)⟩, [strip405Cell0, strip405Cell1, strip405Cell2]⟩]⟩

theorem strip405Box0_checked : strip405Box0.check 15 = true := by decide +kernel

def strip405Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip405Box0, strip405Box0_checked⟩]

end Sharp.Step15.CountPlacement
