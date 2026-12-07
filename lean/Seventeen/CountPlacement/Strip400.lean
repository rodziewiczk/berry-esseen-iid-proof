module

public import Seventeen.Cover.Strip400

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip400Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(10/21), (401/840)⟩, ⟨(-1/2), 0⟩, strip400From0.certified 0 (by decide +kernel)⟩

def strip400Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(10/21), (401/840)⟩, ⟨0, (1/2)⟩, strip400From0.certified 1 (by decide +kernel)⟩

def strip400Box0 : CountCover :=
  ⟨⟨⟨(10/21), (401/840)⟩, ⟨(-7967/12500), (14127/25000)⟩, (19/2000), (2483/2500), (29783/100000), (28317/100000), (881/100000), (19/2000), (601844039/600000000), ⟨(624290981/1250000000), (625059/1250000)⟩, ⟨(-4979845053/15625000000), (8830208493/31250000000)⟩⟩,
   [⟨⟨(10/21), (401/840)⟩, [strip400Cell0, strip400Cell1]⟩]⟩

theorem strip400Box0_checked : strip400Box0.check 17 = true := by decide +kernel

def strip400Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip400Box0, strip400Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
