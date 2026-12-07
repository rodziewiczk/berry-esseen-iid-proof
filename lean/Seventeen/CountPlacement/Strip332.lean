module

public import Seventeen.Cover.Strip332

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip332Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(83/210), (111/280)⟩, ⟨0, (1/2)⟩, strip332From0.certified 0 (by decide +kernel)⟩

def strip332Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(83/210), (111/280)⟩, ⟨(-1/2), 0⟩, strip332From0.certified 1 (by decide +kernel)⟩

def strip332Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(83/210), (111/280)⟩, ⟨0, (1/2)⟩, strip332From0.certified 2 (by decide +kernel)⟩

def strip332Box0 : CountCover :=
  ⟨⟨⟨(83/210), (111/280)⟩, ⟨(-61317/50000), (23357/25000)⟩, (7723/100000), (94857/100000), (8303/25000), (47449/100000), (7723/100000), (3761/50000), (373110357497/350000000000), ⟨(2444508863/5000000000), (4937771769/10000000000)⟩, ⟨(-302769351559773/500000000000000), (115331535208533/250000000000000)⟩⟩,
   [⟨⟨(83/210), (111/280)⟩, [strip332Cell0, strip332Cell1, strip332Cell2]⟩]⟩

theorem strip332Box0_checked : strip332Box0.check 17 = true := by decide +kernel

def strip332Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip332Box0, strip332Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
