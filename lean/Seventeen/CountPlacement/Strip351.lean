module

public import Seventeen.Cover.Strip351

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip351Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(117/280), (44/105)⟩, ⟨(-1/2), 0⟩, strip351From0.certified 0 (by decide +kernel)⟩

def strip351Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(117/280), (44/105)⟩, ⟨0, (1/2)⟩, strip351From0.certified 1 (by decide +kernel)⟩

def strip351Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(117/280), (44/105)⟩, ⟨(-1/2), 0⟩, strip351From0.certified 2 (by decide +kernel)⟩

def strip351Box0 : CountCover :=
  ⟨⟨⟨(117/280), (44/105)⟩, ⟨(-106573/100000), (83009/100000)⟩, (2891/50000), (9611/10000), (15891/50000), (2129/5000), (5589/100000), (2891/50000), (109193031401/105000000000), ⟨(4932063979/10000000000), (310523681/625000000)⟩, ⟨(-33093440255213/62500000000000), (25776260236129/62500000000000)⟩⟩,
   [⟨⟨(117/280), (44/105)⟩, [strip351Cell0, strip351Cell1, strip351Cell2]⟩]⟩

theorem strip351Box0_checked : strip351Box0.check 17 = true := by decide +kernel

def strip351Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip351Box0, strip351Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
