module

public import Seventeen.Cover.Strip344

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip344Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(43/105), (23/56)⟩, ⟨0, (1/2)⟩, strip344From0.certified 0 (by decide +kernel)⟩

def strip344Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(43/105), (23/56)⟩, ⟨(-1/2), 0⟩, strip344From0.certified 1 (by decide +kernel)⟩

def strip344Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(43/105), (23/56)⟩, ⟨0, (1/2)⟩, strip344From0.certified 2 (by decide +kernel)⟩

def strip344Box0 : CountCover :=
  ⟨⟨⟨(43/105), (23/56)⟩, ⟨(-28119/25000), (86799/100000)⟩, (6437/100000), (23913/25000), (1291/4000), (11093/25000), (1587/25000), (6437/100000), (587296792963/560000000000), ⟨(1229364823/2500000000), (991593731/2000000000)⟩, ⟨(-27882624121989/50000000000000), (86069344257069/200000000000000)⟩⟩,
   [⟨⟨(43/105), (23/56)⟩, [strip344Cell0, strip344Cell1, strip344Cell2]⟩]⟩

theorem strip344Box0_checked : strip344Box0.check 17 = true := by decide +kernel

def strip344Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip344Box0, strip344Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
