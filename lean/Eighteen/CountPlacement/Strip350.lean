module

public import Eighteen.Cover.Strip350

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip350Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(5/12), (117/280)⟩, ⟨(-1/2), 0⟩, strip350From0.certified 0 (by decide +kernel)⟩

def strip350Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(5/12), (117/280)⟩, ⟨0, (1/2)⟩, strip350From0.certified 1 (by decide +kernel)⟩

def strip350Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(5/12), (117/280)⟩, ⟨(-1/2), 0⟩, strip350From0.certified 2 (by decide +kernel)⟩

def strip350Box0 : CountCover :=
  ⟨⟨⟨(5/12), (117/280)⟩, ⟨(-105443/100000), (40951/50000)⟩, (5649/100000), (96393/100000), (31259/100000), (4213/10000), (5473/100000), (5649/100000), (1457590290881/1400000000000), ⟨(986013297/2000000000), (2481888819/5000000000)⟩, ⟨(-261697802741817/500000000000000), (101635829026869/250000000000000)⟩⟩,
   [⟨⟨(5/12), (117/280)⟩, [strip350Cell0, strip350Cell1, strip350Cell2]⟩]⟩

theorem strip350Box0_checked : strip350Box0.check 18 = true := by decide +kernel

def strip350Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip350Box0, strip350Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
