module

public import Seventeen.Cover.Strip380

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip380Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(19/42), (127/280)⟩, ⟨0, (1/2)⟩, strip380From0.certified 0 (by decide +kernel)⟩

def strip380Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(19/42), (127/280)⟩, ⟨(-1/2), 0⟩, strip380From0.certified 1 (by decide +kernel)⟩

def strip380Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(19/42), (127/280)⟩, ⟨0, (1/2)⟩, strip380From0.certified 2 (by decide +kernel)⟩

def strip380Box0 : CountCover :=
  ⟨⟨⟨(19/42), (127/280)⟩, ⟨(-40929/50000), (8443/12500)⟩, (2949/100000), (19599/20000), (15191/50000), (8629/25000), (541/20000), (2949/100000), (405199668271/400000000000), ⟨(4977272609/10000000000), (1248947291/2500000000)⟩, ⟨(-51118163673339/125000000000000), (10544861977913/31250000000000)⟩⟩,
   [⟨⟨(19/42), (127/280)⟩, [strip380Cell0, strip380Cell1, strip380Cell2]⟩]⟩

theorem strip380Box0_checked : strip380Box0.check 17 = true := by decide +kernel

def strip380Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip380Box0, strip380Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
