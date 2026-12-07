module

public import Seventeen.Cover.Strip309

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip309Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(103/280), (31/84)⟩, ⟨(-1/2), 0⟩, strip309From0.certified 0 (by decide +kernel)⟩

def strip309Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(103/280), (31/84)⟩, ⟨0, (1/2)⟩, strip309From0.certified 1 (by decide +kernel)⟩

def strip309Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(103/280), (31/84)⟩, ⟨(-1/2), 0⟩, strip309From0.certified 2 (by decide +kernel)⟩

def strip309Box0 : CountCover :=
  ⟨⟨⟨(103/280), (31/84)⟩, ⟨(-71443/50000), (107337/100000)⟩, (2159/20000), (4661/5000), (17927/50000), (53541/100000), (2159/20000), (599/6250), (93008484613/84000000000), ⟨(1205555539/2500000000), (4890822773/10000000000)⟩, ⟨(-349415051371439/500000000000000), (524966243985501/1000000000000000)⟩⟩,
   [⟨⟨(103/280), (31/84)⟩, [strip309Cell0, strip309Cell1, strip309Cell2]⟩]⟩

theorem strip309Box0_checked : strip309Box0.check 17 = true := by decide +kernel

def strip309Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip309Box0, strip309Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
