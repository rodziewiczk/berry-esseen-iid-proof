module

public import Step15.Cover.Strip410

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip410Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(41/84), (137/280)⟩, ⟨0, (1/2)⟩, strip410From0.certified 0 (by decide +kernel)⟩

def strip410Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(41/84), (137/280)⟩, ⟨(-1/2), 0⟩, strip410From0.certified 1 (by decide +kernel)⟩

def strip410Box0 : CountCover :=
  ⟨⟨⟨(41/84), (137/280)⟩, ⟨(-28009/50000), (26241/50000)⟩, (261/100000), (99783/100000), (30081/100000), (3241/12500), (61/25000), (261/100000), (2801929087957/2800000000000), ⟨(999716513/2000000000), (2500296003/5000000000)⟩, ⟨(-70030790748027/250000000000000), (65610267414723/250000000000000)⟩⟩,
   [⟨⟨(41/84), (137/280)⟩, [strip410Cell0, strip410Cell1]⟩]⟩

theorem strip410Box0_checked : strip410Box0.check 15 = true := by decide +kernel

def strip410Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip410Box0, strip410Box0_checked⟩]

end Sharp.Step15.CountPlacement
