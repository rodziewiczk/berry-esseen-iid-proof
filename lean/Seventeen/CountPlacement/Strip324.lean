module

public import Seventeen.Cover.Strip324

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip324Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(27/70), (65/168)⟩, ⟨(-1/2), 0⟩, strip324From0.certified 0 (by decide +kernel)⟩

def strip324Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(27/70), (65/168)⟩, ⟨0, (1/2)⟩, strip324From0.certified 1 (by decide +kernel)⟩

def strip324Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(27/70), (65/168)⟩, ⟨(-1/2), 0⟩, strip324From0.certified 2 (by decide +kernel)⟩

def strip324Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(27/70), (65/168)⟩, ⟨0, (1/2)⟩, strip324From0.certified 3 (by decide +kernel)⟩

def strip324Box0 : CountCover :=
  ⟨⟨⟨(27/70), (65/168)⟩, ⟨(-129451/100000), (9799/10000)⟩, (8709/100000), (18863/20000), (34007/100000), (6177/12500), (8709/100000), (257/3125), (1812938133203/1680000000000), ⟨(1216908931/2500000000), (4922726971/10000000000)⟩, ⟨(-637251929122921/1000000000000000), (48237801588829/100000000000000)⟩⟩,
   [⟨⟨(27/70), (65/168)⟩, [strip324Cell0, strip324Cell1, strip324Cell2, strip324Cell3]⟩]⟩

theorem strip324Box0_checked : strip324Box0.check 17 = true := by decide +kernel

def strip324Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip324Box0, strip324Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
