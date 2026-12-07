module

public import Eighteen.Cover.Strip402

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip402Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(67/140), (403/840)⟩, ⟨0, (1/2)⟩, strip402From0.certified 0 (by decide +kernel)⟩

def strip402Cell1 : CountRectangle :=
  ⟨1, 9, ⟨(67/140), (403/840)⟩, ⟨(-1/2), 0⟩, strip402From0.certified 1 (by decide +kernel)⟩

def strip402Box0 : CountCover :=
  ⟨⟨⟨(67/140), (403/840)⟩, ⟨(-30529/50000), (27331/50000)⟩, (327/50000), (3111/3125), (29541/100000), (27373/100000), (61/10000), (327/50000), (300737950379/300000000000), ⟨(1248851513/2500000000), (4999537507/10000000000)⟩, ⟨(-152630880551203/500000000000000), (136642359603817/500000000000000)⟩⟩,
   [⟨⟨(67/140), (403/840)⟩, [strip402Cell0, strip402Cell1]⟩]⟩

theorem strip402Box0_checked : strip402Box0.check 18 = true := by decide +kernel

def strip402Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip402Box0, strip402Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
