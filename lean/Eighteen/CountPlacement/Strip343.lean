module

public import Eighteen.Cover.Strip343

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip343Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(49/120), (43/105)⟩, ⟨(-1/2), 0⟩, strip343From0.certified 0 (by decide +kernel)⟩

def strip343Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(49/120), (43/105)⟩, ⟨0, (1/2)⟩, strip343From0.certified 1 (by decide +kernel)⟩

def strip343Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(49/120), (43/105)⟩, ⟨(-1/2), 0⟩, strip343From0.certified 2 (by decide +kernel)⟩

def strip343Box0 : CountCover :=
  ⟨⟨⟨(49/120), (43/105)⟩, ⟨(-110917/100000), (21351/25000)⟩, (6239/100000), (95993/100000), (31643/100000), (21907/50000), (1543/25000), (6239/100000), (1102582540849/1050000000000), ⟨(2457627017/5000000000), (990515361/2000000000)⟩, ⟨(-109864992296037/200000000000000), (21148493472711/50000000000000)⟩⟩,
   [⟨⟨(49/120), (43/105)⟩, [strip343Cell0, strip343Cell1, strip343Cell2]⟩]⟩

theorem strip343Box0_checked : strip343Box0.check 18 = true := by decide +kernel

def strip343Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip343Box0, strip343Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
