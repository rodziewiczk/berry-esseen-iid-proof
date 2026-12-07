module

public import Eighteen.Cover.Strip309

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip309Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(103/280), (31/84)⟩, ⟨(-1/2), 0⟩, strip309From0.certified 0 (by decide +kernel)⟩

def strip309Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(103/280), (31/84)⟩, ⟨0, (1/2)⟩, strip309From0.certified 1 (by decide +kernel)⟩

def strip309Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(103/280), (31/84)⟩, ⟨(-1/2), 0⟩, strip309From0.certified 2 (by decide +kernel)⟩

def strip309Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(103/280), (31/84)⟩, ⟨0, (1/2)⟩, strip309From0.certified 3 (by decide +kernel)⟩

def strip309Box0 : CountCover :=
  ⟨⟨⟨(103/280), (31/84)⟩, ⟨(-13753/10000), (51557/50000)⟩, (2471/25000), (11761/12500), (1074/3125), (51909/100000), (2471/25000), (2203/25000), (93008484613/84000000000), ⟨(1205555539/2500000000), (4882034259/10000000000)⟩, ⟨(-67142617164027/100000000000000), (251703040291263/500000000000000)⟩⟩,
   [⟨⟨(103/280), (31/84)⟩, [strip309Cell0, strip309Cell1, strip309Cell2, strip309Cell3]⟩]⟩

theorem strip309Box0_checked : strip309Box0.check 18 = true := by decide +kernel

def strip309Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip309Box0, strip309Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
