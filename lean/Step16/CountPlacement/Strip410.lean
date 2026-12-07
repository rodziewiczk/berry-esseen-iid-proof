module

public import Step16.Cover.Strip410

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip410Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(41/84), (137/280)⟩, ⟨(-1/2), 0⟩, strip410From0.certified 0 (by decide +kernel)⟩

def strip410Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(41/84), (137/280)⟩, ⟨0, (1/2)⟩, strip410From0.certified 1 (by decide +kernel)⟩

def strip410Box0 : CountCover :=
  ⟨⟨⟨(41/84), (137/280)⟩, ⟨(-54909/100000), (1608/3125)⟩, (129/100000), (49949/50000), (932/3125), (25491/100000), (61/50000), (129/100000), (2801929087957/2800000000000), ⟨(999716513/2000000000), (124991457/250000000)⟩, ⟨(-6863155912413/25000000000000), (25123282857/97656250000)⟩⟩,
   [⟨⟨(41/84), (137/280)⟩, [strip410Cell0, strip410Cell1]⟩]⟩

theorem strip410Box0_checked : strip410Box0.check 16 = true := by decide +kernel

def strip410Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip410Box0, strip410Box0_checked⟩]

end Sharp.Step16.CountPlacement
