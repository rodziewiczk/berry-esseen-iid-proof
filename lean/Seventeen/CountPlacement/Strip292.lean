module

public import Seventeen.Cover.Strip292

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip292Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(73/210), (86995593937619/250000000000000)⟩, ⟨0, (1/8)⟩, strip292From0.certified 0 (by decide +kernel)⟩

def strip292Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(73/210), (293/840)⟩, ⟨(1/8), (3/16)⟩, strip292From0.certified 1 (by decide +kernel)⟩

def strip292Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(73/210), (293/840)⟩, ⟨(3/16), (1/4)⟩, strip292From0.certified 2 (by decide +kernel)⟩

def strip292Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(73/210), (293/840)⟩, ⟨(1/4), (1/2)⟩, strip292From0.certified 3 (by decide +kernel)⟩

def strip292Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(73/210), (293/840)⟩, ⟨(-1/2), 0⟩, strip292From0.certified 4 (by decide +kernel)⟩

def strip292Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(73/210), (293/840)⟩, ⟨0, (1/4)⟩, strip292From0.certified 5 (by decide +kernel)⟩

def strip292Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(73/210), (293/840)⟩, ⟨(1/4), (1/2)⟩, strip292From0.certified 6 (by decide +kernel)⟩

def strip292Cell7 : CountRectangle :=
  ⟨7, 7, ⟨(73/210), (293/840)⟩, ⟨(-1/2), 0⟩, strip292From0.certified 7 (by decide +kernel)⟩

def strip292Box0 : CountCover :=
  ⟨⟨⟨(73/210), (293/840)⟩, ⟨(-81459/50000), (122287/100000)⟩, (14297/100000), (91461/100000), (3963/10000), (60021/100000), (14297/100000), (11731/100000), (4809153970681/4200000000000), ⟨(4762142851/10000000000), (2426682097/5000000000)⟩, ⟨(-197675096939523/250000000000000), (296751673595839/500000000000000)⟩⟩,
   [⟨⟨(73/210), (86995593937619/250000000000000)⟩, [strip292Cell0, strip292Cell1, strip292Cell2, strip292Cell3, strip292Cell4, strip292Cell5, strip292Cell6, strip292Cell7]⟩,
    ⟨⟨(86995593937619/250000000000000), (293/840)⟩, [strip292Cell1, strip292Cell2, strip292Cell3, strip292Cell4, strip292Cell5, strip292Cell6, strip292Cell7]⟩]⟩

theorem strip292Box0_checked : strip292Box0.check 17 = true := by decide +kernel

def strip292Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip292Box0, strip292Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
