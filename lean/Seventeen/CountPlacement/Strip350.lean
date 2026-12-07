module

public import Seventeen.Cover.Strip350

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip350Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(5/12), (117/280)⟩, ⟨(-1/2), 0⟩, strip350From0.certified 0 (by decide +kernel)⟩

def strip350Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(5/12), (117/280)⟩, ⟨0, (1/2)⟩, strip350From0.certified 1 (by decide +kernel)⟩

def strip350Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(7085043984934847/17000000000000000), (117/280)⟩, ⟨(-1/2), 0⟩, strip350From0.certified 2 (by decide +kernel)⟩

def strip350Box0 : CountCover :=
  ⟨⟨⟨(5/12), (117/280)⟩, ⟨(-26849/25000), (83543/100000)⟩, (47/800), (19209/20000), (15923/50000), (4283/10000), (1139/20000), (47/800), (1457590290881/1400000000000), ⟨(986013297/2000000000), (4966975271/10000000000)⟩, ⟨(-133358319051079/250000000000000), (414956015065153/1000000000000000)⟩⟩,
   [⟨⟨(5/12), (7085043984934847/17000000000000000)⟩, [strip350Cell0, strip350Cell1]⟩,
    ⟨⟨(7085043984934847/17000000000000000), (117/280)⟩, [strip350Cell0, strip350Cell1, strip350Cell2]⟩]⟩

theorem strip350Box0_checked : strip350Box0.check 17 = true := by decide +kernel

def strip350Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip350Box0, strip350Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
