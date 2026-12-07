module

public import Step15.Cover.Strip412

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip412Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(103/210), (59/120)⟩, ⟨0, (1/2)⟩, strip412From0.certified 0 (by decide +kernel)⟩

def strip412Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(103/210), (59/120)⟩, ⟨(-1/2), 0⟩, strip412From0.certified 1 (by decide +kernel)⟩

def strip412Box0 : CountCover :=
  ⟨⟨⟨(103/210), (59/120)⟩, ⟨(-1349/2500), (12807/25000)⟩, (81/100000), (24983/25000), (30047/100000), (6311/25000), (19/25000), (81/100000), (1200500080939/1200000000000), ⟨(624886611/1250000000), (2499922777/5000000000)⟩, ⟨(-3372395826173/12500000000000), (32016511005039/125000000000000)⟩⟩,
   [⟨⟨(103/210), (59/120)⟩, [strip412Cell0, strip412Cell1]⟩]⟩

theorem strip412Box0_checked : strip412Box0.check 15 = true := by decide +kernel

def strip412Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip412Box0, strip412Box0_checked⟩]

end Sharp.Step15.CountPlacement
