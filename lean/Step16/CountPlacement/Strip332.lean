module

public import Step16.Cover.Strip332

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip332Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(83/210), (111/280)⟩, ⟨(-1/2), 0⟩, strip332From0.certified 0 (by decide +kernel)⟩

def strip332Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(83/210), (111/280)⟩, ⟨0, (1/2)⟩, strip332From0.certified 1 (by decide +kernel)⟩

def strip332Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(83/210), (111/280)⟩, ⟨(-1/2), 0⟩, strip332From0.certified 2 (by decide +kernel)⟩

def strip332Box0 : CountCover :=
  ⟨⟨⟨(83/210), (111/280)⟩, ⟨(-126909/100000), (48419/50000)⟩, (4153/50000), (47087/50000), (34369/100000), (24367/50000), (4153/50000), (252/3125), (373110357497/350000000000), ⟨(2444508863/5000000000), (2472166101/5000000000)⟩, ⟨(-313740127711809/500000000000000), (119699810444319/250000000000000)⟩⟩,
   [⟨⟨(83/210), (111/280)⟩, [strip332Cell0, strip332Cell1, strip332Cell2]⟩]⟩

theorem strip332Box0_checked : strip332Box0.check 16 = true := by decide +kernel

def strip332Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip332Box0, strip332Box0_checked⟩]

end Sharp.Step16.CountPlacement
