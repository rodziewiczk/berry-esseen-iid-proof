module

public import Step16.Cover.Strip366

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip366Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(61/140), (11164626076201/25600000000000)⟩, ⟨0, (1/2)⟩, strip366From0.certified 0 (by decide +kernel)⟩

def strip366Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(61/140), (367/840)⟩, ⟨(-1/2), 0⟩, strip366From0.certified 1 (by decide +kernel)⟩

def strip366Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(61/140), (367/840)⟩, ⟨0, (1/2)⟩, strip366From0.certified 2 (by decide +kernel)⟩

def strip366Box0 : CountCover :=
  ⟨⟨⟨(61/140), (367/840)⟩, ⟨(-95797/100000), (38283/50000)⟩, (909/20000), (96779/100000), (984/3125), (39247/100000), (1059/25000), (909/20000), (1228932896039/1200000000000), ⟨(2479250627/5000000000), (7981733/16000000)⟩, ⟨(-764626076201/1600000000000), (305564684439/800000000000)⟩⟩,
   [⟨⟨(61/140), (11164626076201/25600000000000)⟩, [strip366Cell0, strip366Cell1, strip366Cell2]⟩,
    ⟨⟨(11164626076201/25600000000000), (367/840)⟩, [strip366Cell1, strip366Cell2]⟩]⟩

theorem strip366Box0_checked : strip366Box0.check 16 = true := by decide +kernel

def strip366Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip366Box0, strip366Box0_checked⟩]

end Sharp.Step16.CountPlacement
