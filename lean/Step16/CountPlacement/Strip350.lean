module

public import Step16.Cover.Strip350

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip350Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(5/12), (117/280)⟩, ⟨0, (1/2)⟩, strip350From0.certified 0 (by decide +kernel)⟩

def strip350Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(5/12), (117/280)⟩, ⟨(-1/2), 0⟩, strip350From0.certified 1 (by decide +kernel)⟩

def strip350Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(5/12), (117/280)⟩, ⟨0, (1/2)⟩, strip350From0.certified 2 (by decide +kernel)⟩

def strip350Box0 : CountCover :=
  ⟨⟨⟨(5/12), (117/280)⟩, ⟨(-109997/100000), (85679/100000)⟩, (6183/100000), (95607/100000), (32593/100000), (21877/50000), (5991/100000), (6183/100000), (1457590290881/1400000000000), ⟨(986013297/2000000000), (4971085657/10000000000)⟩, ⟨(-546804509013029/1000000000000000), (425917648006103/1000000000000000)⟩⟩,
   [⟨⟨(5/12), (117/280)⟩, [strip350Cell0, strip350Cell1, strip350Cell2]⟩]⟩

theorem strip350Box0_checked : strip350Box0.check 16 = true := by decide +kernel

def strip350Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip350Box0, strip350Box0_checked⟩]

end Sharp.Step16.CountPlacement
