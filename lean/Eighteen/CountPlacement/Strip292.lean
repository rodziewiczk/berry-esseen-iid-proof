module

public import Eighteen.Cover.Strip292

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip292Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(73/210), (293/840)⟩, ⟨(-1/2), 0⟩, strip292From0.certified 0 (by decide +kernel)⟩

def strip292Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(73/210), (293/840)⟩, ⟨0, (1/4)⟩, strip292From0.certified 1 (by decide +kernel)⟩

def strip292Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(73/210), (293/840)⟩, ⟨(1/4), (1/2)⟩, strip292From0.certified 2 (by decide +kernel)⟩

def strip292Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(73/210), (293/840)⟩, ⟨(-1/2), 0⟩, strip292From0.certified 3 (by decide +kernel)⟩

def strip292Box0 : CountCover :=
  ⟨⟨⟨(73/210), (293/840)⟩, ⟨(-75713/50000), (22623/20000)⟩, (12091/100000), (46543/50000), (36589/100000), (11353/20000), (12091/100000), (9997/100000), (4809153970681/4200000000000), ⟨(4762142851/10000000000), (604486691/1250000000)⟩, ⟨(-45767500835683/62500000000000), (13675302410493/25000000000000)⟩⟩,
   [⟨⟨(73/210), (293/840)⟩, [strip292Cell0, strip292Cell1, strip292Cell2, strip292Cell3]⟩]⟩

theorem strip292Box0_checked : strip292Box0.check 18 = true := by decide +kernel

def strip292Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip292Box0, strip292Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
