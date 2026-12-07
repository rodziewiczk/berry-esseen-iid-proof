module

public import Step16.Cover.Strip402

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip402Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(67/140), (403/840)⟩, ⟨0, (1/2)⟩, strip402From0.certified 0 (by decide +kernel)⟩

def strip402Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(67/140), (403/840)⟩, ⟨(-1/2), 0⟩, strip402From0.certified 1 (by decide +kernel)⟩

def strip402Box0 : CountCover :=
  ⟨⟨⟨(67/140), (403/840)⟩, ⟨(-62803/100000), (56233/100000)⟩, (219/25000), (19867/20000), (30003/100000), (28087/100000), (81/10000), (219/25000), (300737950379/300000000000), ⟨(1248851513/2500000000), (1000275801/2000000000)⟩, ⟨(-62820321130203/200000000000000), (56248509117633/200000000000000)⟩⟩,
   [⟨⟨(67/140), (403/840)⟩, [strip402Cell0, strip402Cell1]⟩]⟩

theorem strip402Box0_checked : strip402Box0.check 16 = true := by decide +kernel

def strip402Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip402Box0, strip402Box0_checked⟩]

end Sharp.Step16.CountPlacement
