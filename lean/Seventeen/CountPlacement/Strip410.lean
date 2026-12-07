module

public import Seventeen.Cover.Strip410

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip410Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(41/84), (137/280)⟩, ⟨0, (1/2)⟩, strip410From0.certified 0 (by decide +kernel)⟩

def strip410Cell1 : CountRectangle :=
  ⟨1, 9, ⟨(41/84), (137/280)⟩, ⟨(-1/2), 0⟩, strip410From0.certified 1 (by decide +kernel)⟩

def strip410Box0 : CountCover :=
  ⟨⟨⟨(41/84), (137/280)⟩, ⟨(-10789/20000), (25273/50000)⟩, (11/100000), (12499/12500), (29613/100000), (25137/100000), (1/10000), (11/100000), (2801929087957/2800000000000), ⟨(999716513/2000000000), (499891663/1000000000)⟩, ⟨(-5393331152107/20000000000000), (12633761998999/50000000000000)⟩⟩,
   [⟨⟨(41/84), (137/280)⟩, [strip410Cell0, strip410Cell1]⟩]⟩

theorem strip410Box0_checked : strip410Box0.check 17 = true := by decide +kernel

def strip410Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip410Box0, strip410Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
