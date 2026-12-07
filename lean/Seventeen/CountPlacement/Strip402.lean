module

public import Seventeen.Cover.Strip402

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip402Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(67/140), (403/840)⟩, ⟨(-1/2), 0⟩, strip402From0.certified 0 (by decide +kernel)⟩

def strip402Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(67/140), (403/840)⟩, ⟨0, (1/2)⟩, strip402From0.certified 1 (by decide +kernel)⟩

def strip402Box0 : CountCover :=
  ⟨⟨⟨(67/140), (403/840)⟩, ⟨(-773/1250), (13841/25000)⟩, (379/50000), (49727/50000), (5951/20000), (27691/100000), (141/20000), (379/50000), (300737950379/300000000000), ⟨(1248851513/2500000000), (2500181503/5000000000)⟩, ⟨(-1932640301819/6250000000000), (34605012183023/125000000000000)⟩⟩,
   [⟨⟨(67/140), (403/840)⟩, [strip402Cell0, strip402Cell1]⟩]⟩

theorem strip402Box0_checked : strip402Box0.check 17 = true := by decide +kernel

def strip402Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip402Box0, strip402Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
