module

public import Seventeen.Cover.Strip382

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip382Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(191/420), (383/840)⟩, ⟨0, (1/2)⟩, strip382From0.certified 0 (by decide +kernel)⟩

def strip382Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(191/420), (383/840)⟩, ⟨(-1/2), 0⟩, strip382From0.certified 1 (by decide +kernel)⟩

def strip382Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(191/420), (383/840)⟩, ⟨0, (1/2)⟩, strip382From0.certified 2 (by decide +kernel)⟩

def strip382Box0 : CountCover :=
  ⟨⟨⟨(191/420), (383/840)⟩, ⟨(-40053/50000), (13293/20000)⟩, (2747/100000), (98127/100000), (15147/50000), (6783/20000), (2517/100000), (2747/100000), (607016508473/600000000000), ⟨(2489746547/5000000000), (1249188961/2500000000)⟩, ⟨(-50033765454933/125000000000000), (16605468858573/50000000000000)⟩⟩,
   [⟨⟨(191/420), (383/840)⟩, [strip382Cell0, strip382Cell1, strip382Cell2]⟩]⟩

theorem strip382Box0_checked : strip382Box0.check 17 = true := by decide +kernel

def strip382Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip382Box0, strip382Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
