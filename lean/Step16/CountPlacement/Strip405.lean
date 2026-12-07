module

public import Step16.Cover.Strip405

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip405Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(27/56), (29/60)⟩, ⟨0, (1/2)⟩, strip405From0.certified 0 (by decide +kernel)⟩

def strip405Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(27/56), (29/60)⟩, ⟨(-1/2), 0⟩, strip405From0.certified 1 (by decide +kernel)⟩

def strip405Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(1931902528339487/4000000000000000), (29/60)⟩, ⟨0, (1/2)⟩, strip405From0.certified 2 (by decide +kernel)⟩

def strip405Box0 : CountCover :=
  ⟨⟨⟨(27/56), (29/60)⟩, ⟨(-11977/20000), (13617/25000)⟩, (591/100000), (49773/50000), (29927/100000), (27127/100000), (549/100000), (591/100000), (100166774781/100000000000), ⟨(4996810207/10000000000), (5000915889/10000000000)⟩, ⟨(-59895969602553/200000000000000), (68097471660513/250000000000000)⟩⟩,
   [⟨⟨(27/56), (1931902528339487/4000000000000000)⟩, [strip405Cell0, strip405Cell1]⟩,
    ⟨⟨(1931902528339487/4000000000000000), (29/60)⟩, [strip405Cell0, strip405Cell1, strip405Cell2]⟩]⟩

theorem strip405Box0_checked : strip405Box0.check 16 = true := by decide +kernel

def strip405Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip405Box0, strip405Box0_checked⟩]

end Sharp.Step16.CountPlacement
