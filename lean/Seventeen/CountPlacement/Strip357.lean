module

public import Seventeen.Cover.Strip357

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip357Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(17/40), (179/420)⟩, ⟨(-1/2), 0⟩, strip357From0.certified 0 (by decide +kernel)⟩

def strip357Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(17/40), (179/420)⟩, ⟨0, (1/2)⟩, strip357From0.certified 1 (by decide +kernel)⟩

def strip357Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(17/40), (179/420)⟩, ⟨(-1/2), 0⟩, strip357From0.certified 2 (by decide +kernel)⟩

def strip357Box0 : CountCover :=
  ⟨⟨⟨(17/40), (179/420)⟩, ⟨(-101591/100000), (79807/100000)⟩, (163/3125), (48249/50000), (31439/100000), (40987/100000), (2483/50000), (163/3125), (36158844051/35000000000), ⟨(4943429983/10000000000), (4976146999/10000000000)⟩, ⟨(-505531749775409/1000000000000000), (397131363549193/1000000000000000)⟩⟩,
   [⟨⟨(17/40), (179/420)⟩, [strip357Cell0, strip357Cell1, strip357Cell2]⟩]⟩

theorem strip357Box0_checked : strip357Box0.check 17 = true := by decide +kernel

def strip357Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip357Box0, strip357Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
