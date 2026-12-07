module

public import Step16.Cover.Strip357

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip357Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(17/40), (179/420)⟩, ⟨0, (1/2)⟩, strip357From0.certified 0 (by decide +kernel)⟩

def strip357Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(17/40), (179/420)⟩, ⟨(-1/2), 0⟩, strip357From0.certified 1 (by decide +kernel)⟩

def strip357Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(17/40), (179/420)⟩, ⟨0, (1/2)⟩, strip357From0.certified 2 (by decide +kernel)⟩

def strip357Box0 : CountCover :=
  ⟨⟨⟨(17/40), (179/420)⟩, ⟨(-12967/12500), (20409/25000)⟩, (683/12500), (48063/50000), (32053/100000), (5223/12500), (5199/100000), (683/12500), (36158844051/35000000000), ⟨(4943429983/10000000000), (4979630049/10000000000)⟩, ⟨(-64570862845383/125000000000000), (101629269670041/250000000000000)⟩⟩,
   [⟨⟨(17/40), (179/420)⟩, [strip357Cell0, strip357Cell1, strip357Cell2]⟩]⟩

theorem strip357Box0_checked : strip357Box0.check 16 = true := by decide +kernel

def strip357Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip357Box0, strip357Box0_checked⟩]

end Sharp.Step16.CountPlacement
