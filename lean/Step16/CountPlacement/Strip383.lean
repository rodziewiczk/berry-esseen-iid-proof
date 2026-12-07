module

public import Step16.Cover.Strip383

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip383Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(383/840), (16/35)⟩, ⟨(-1/2), 0⟩, strip383From0.certified 0 (by decide +kernel)⟩

def strip383Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(383/840), (16/35)⟩, ⟨0, (1/2)⟩, strip383From0.certified 1 (by decide +kernel)⟩

def strip383Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(383/840), (16/35)⟩, ⟨(-1/2), 0⟩, strip383From0.certified 2 (by decide +kernel)⟩

def strip383Box0 : CountCover :=
  ⟨⟨⟨(383/840), (16/35)⟩, ⟨(-20131/25000), (67053/100000)⟩, (2783/100000), (97993/100000), (15317/50000), (34163/100000), (1271/50000), (2783/100000), (25276697819/25000000000), ⟨(2490280141/5000000000), (4999026309/10000000000)⟩, ⟨(-100635398626479/250000000000000), (335199711097377/1000000000000000)⟩⟩,
   [⟨⟨(383/840), (16/35)⟩, [strip383Cell0, strip383Cell1, strip383Cell2]⟩]⟩

theorem strip383Box0_checked : strip383Box0.check 16 = true := by decide +kernel

def strip383Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip383Box0, strip383Box0_checked⟩]

end Sharp.Step16.CountPlacement
