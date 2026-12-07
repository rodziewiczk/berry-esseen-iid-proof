module

public import Eighteen.Cover.Strip319

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip319Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(319/840), (8/21)⟩, ⟨0, (1/2)⟩, strip319From0.certified 0 (by decide +kernel)⟩

def strip319Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(319/840), (8/21)⟩, ⟨(-1/2), 0⟩, strip319From0.certified 1 (by decide +kernel)⟩

def strip319Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(319/840), (8/21)⟩, ⟨0, (1/2)⟩, strip319From0.certified 2 (by decide +kernel)⟩

def strip319Box0 : CountCover :=
  ⟨⟨⟨(319/840), (8/21)⟩, ⟨(-25941/20000), (9773/10000)⟩, (349/4000), (94647/100000), (16707/50000), (49503/100000), (349/4000), (4053/50000), (76158432473/70000000000), ⟨(4853275187/10000000000), (4905862683/10000000000)⟩, ⟨(-127262983859703/200000000000000), (47944996000959/100000000000000)⟩⟩,
   [⟨⟨(319/840), (8/21)⟩, [strip319Cell0, strip319Cell1, strip319Cell2]⟩]⟩

theorem strip319Box0_checked : strip319Box0.check 18 = true := by decide +kernel

def strip319Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip319Box0, strip319Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
