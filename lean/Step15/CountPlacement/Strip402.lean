module

public import Step15.Cover.Strip402

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip402Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(67/140), (403/840)⟩, ⟨(-1/2), 0⟩, strip402From0.certified 0 (by decide +kernel)⟩

def strip402Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(67/140), (403/840)⟩, ⟨0, (1/2)⟩, strip402From0.certified 1 (by decide +kernel)⟩

def strip402Box0 : CountCover :=
  ⟨⟨⟨(67/140), (403/840)⟩, ⟨(-64013/100000), (57329/100000)⟩, (253/25000), (24797/25000), (15149/50000), (7141/25000), (93/10000), (253/25000), (300737950379/300000000000), ⟨(1248851513/2500000000), (62533127/125000000)⟩, ⟨(-4002933058651/12500000000000), (3584961637783/12500000000000)⟩⟩,
   [⟨⟨(67/140), (403/840)⟩, [strip402Cell0, strip402Cell1]⟩]⟩

theorem strip402Box0_checked : strip402Box0.check 15 = true := by decide +kernel

def strip402Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip402Box0, strip402Box0_checked⟩]

end Sharp.Step15.CountPlacement
