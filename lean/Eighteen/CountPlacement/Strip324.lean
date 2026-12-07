module

public import Eighteen.Cover.Strip324

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip324Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(27/70), (65/168)⟩, ⟨0, (1/2)⟩, strip324From0.certified 0 (by decide +kernel)⟩

def strip324Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(27/70), (65/168)⟩, ⟨(-1/2), 0⟩, strip324From0.certified 1 (by decide +kernel)⟩

def strip324Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(27/70), (65/168)⟩, ⟨0, (1/2)⟩, strip324From0.certified 2 (by decide +kernel)⟩

def strip324Box0 : CountCover :=
  ⟨⟨⟨(27/70), (65/168)⟩, ⟨(-62899/50000), (95097/100000)⟩, (817/10000), (3797/4000), (1319/4000), (9673/20000), (817/10000), (1547/20000), (1812938133203/1680000000000), ⟨(1216908931/2500000000), (491679119/1000000000)⟩, ⟨(-30926124905981/50000000000000), (46757209179543/100000000000000)⟩⟩,
   [⟨⟨(27/70), (65/168)⟩, [strip324Cell0, strip324Cell1, strip324Cell2]⟩]⟩

theorem strip324Box0_checked : strip324Box0.check 18 = true := by decide +kernel

def strip324Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip324Box0, strip324Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
