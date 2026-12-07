module

public import Eighteen.Cover.Strip386

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip386Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(193/420), (129/280)⟩, ⟨(-1/2), 0⟩, strip386From0.certified 0 (by decide +kernel)⟩

def strip386Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(193/420), (129/280)⟩, ⟨0, (1/2)⟩, strip386From0.certified 1 (by decide +kernel)⟩

def strip386Cell2 : CountRectangle :=
  ⟨2, 9, ⟨(193/420), (129/280)⟩, ⟨(-1/2), 0⟩, strip386From0.certified 2 (by decide +kernel)⟩

def strip386Box0 : CountCover :=
  ⟨⟨⟨(193/420), (129/280)⟩, ⟨(-37781/50000), (31711/50000)⟩, (2231/100000), (98543/100000), (29869/100000), (6451/20000), (64/3125), (2231/100000), (2826022400279/2800000000000), ⟨(99671797/200000000), (4996959847/10000000000)⟩, ⟨(-188790139979507/500000000000000), (158458593708217/500000000000000)⟩⟩,
   [⟨⟨(193/420), (129/280)⟩, [strip386Cell0, strip386Cell1, strip386Cell2]⟩]⟩

theorem strip386Box0_checked : strip386Box0.check 18 = true := by decide +kernel

def strip386Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip386Box0, strip386Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
