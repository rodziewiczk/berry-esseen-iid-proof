module

public import Seventeen.Cover.Strip369

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip369Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(123/280), (37/84)⟩, ⟨0, (1/2)⟩, strip369From0.certified 0 (by decide +kernel)⟩

def strip369Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(123/280), (37/84)⟩, ⟨(-1/2), 0⟩, strip369From0.certified 1 (by decide +kernel)⟩

def strip369Box0 : CountCover :=
  ⟨⟨⟨(123/280), (37/84)⟩, ⟨(-1143/1250), (18359/25000)⟩, (4051/100000), (24319/25000), (15417/50000), (37713/100000), (941/25000), (4051/100000), (858006435331/840000000000), ⟨(4963000861/10000000000), (4988385083/10000000000)⟩, ⟨(-5701724149869/12500000000000), (91581761738797/250000000000000)⟩⟩,
   [⟨⟨(123/280), (37/84)⟩, [strip369Cell0, strip369Cell1]⟩]⟩

theorem strip369Box0_checked : strip369Box0.check 17 = true := by decide +kernel

def strip369Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip369Box0, strip369Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
