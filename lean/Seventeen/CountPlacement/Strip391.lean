module

public import Seventeen.Cover.Strip391

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip391Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(391/840), (7/15)⟩, ⟨(-1/2), 0⟩, strip391From0.certified 0 (by decide +kernel)⟩

def strip391Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(391/840), (7/15)⟩, ⟨0, (1/2)⟩, strip391From0.certified 1 (by decide +kernel)⟩

def strip391Box0 : CountCover :=
  ⟨⟨⟨(391/840), (7/15)⟩, ⟨(-72063/100000), (61547/100000)⟩, (1839/100000), (49361/50000), (3751/12500), (3897/12500), (843/50000), (1839/100000), (15100260167/15000000000), ⟨(199522673/400000000), (156240829/312500000)⟩, ⟨(-11259182860227/31250000000000), (9616154302463/31250000000000)⟩⟩,
   [⟨⟨(391/840), (7/15)⟩, [strip391Cell0, strip391Cell1]⟩]⟩

theorem strip391Box0_checked : strip391Box0.check 17 = true := by decide +kernel

def strip391Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip391Box0, strip391Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
