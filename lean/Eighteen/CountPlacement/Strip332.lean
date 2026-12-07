module

public import Eighteen.Cover.Strip332

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip332Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(83/210), (111/280)⟩, ⟨(-1/2), 0⟩, strip332From0.certified 0 (by decide +kernel)⟩

def strip332Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(83/210), (111/280)⟩, ⟨0, (1/2)⟩, strip332From0.certified 1 (by decide +kernel)⟩

def strip332Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(83/210), (111/280)⟩, ⟨(-1/2), 0⟩, strip332From0.certified 2 (by decide +kernel)⟩

def strip332Box0 : CountCover :=
  ⟨⟨⟨(83/210), (111/280)⟩, ⟨(-23917/20000), (91/100)⟩, (7313/100000), (95371/100000), (8097/25000), (5807/12500), (7313/100000), (7131/100000), (373110357497/350000000000), ⟨(2444508863/5000000000), (2466453613/5000000000)⟩, ⟨(-58990171062121/100000000000000), (224447278783/500000000000)⟩⟩,
   [⟨⟨(83/210), (111/280)⟩, [strip332Cell0, strip332Cell1, strip332Cell2]⟩]⟩

theorem strip332Box0_checked : strip332Box0.check 18 = true := by decide +kernel

def strip332Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip332Box0, strip332Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
