module

public import Step16.Cover.Strip386

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip386Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(193/420), (129/280)⟩, ⟨(-1/2), 0⟩, strip386From0.certified 0 (by decide +kernel)⟩

def strip386Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(193/420), (129/280)⟩, ⟨0, (1/2)⟩, strip386From0.certified 1 (by decide +kernel)⟩

def strip386Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(193/420), (129/280)⟩, ⟨(-1/2), 0⟩, strip386From0.certified 2 (by decide +kernel)⟩

def strip386Box0 : CountCover :=
  ⟨⟨⟨(193/420), (129/280)⟩, ⟨(-19453/25000), (8173/12500)⟩, (2479/100000), (19641/20000), (6103/20000), (16621/50000), (2259/100000), (2479/100000), (2826022400279/2800000000000), ⟨(99671797/200000000), (5000060077/10000000000)⟩, ⟨(-97266168677881/250000000000000), (40865491009321/125000000000000)⟩⟩,
   [⟨⟨(193/420), (129/280)⟩, [strip386Cell0, strip386Cell1, strip386Cell2]⟩]⟩

theorem strip386Box0_checked : strip386Box0.check 16 = true := by decide +kernel

def strip386Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip386Box0, strip386Box0_checked⟩]

end Sharp.Step16.CountPlacement
