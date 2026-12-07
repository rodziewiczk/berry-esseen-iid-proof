module

public import Seventeen.Cover.Strip308

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip308Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(11/30), (103/280)⟩, ⟨(-1/2), 0⟩, strip308From0.certified 0 (by decide +kernel)⟩

def strip308Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(11/30), (103/280)⟩, ⟨0, (1/2)⟩, strip308From0.certified 1 (by decide +kernel)⟩

def strip308Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(11/30), (103/280)⟩, ⟨(-1/2), 0⟩, strip308From0.certified 2 (by decide +kernel)⟩

def strip308Box0 : CountCover :=
  ⟨⟨⟨(11/30), (103/280)⟩, ⟨(-28769/20000), (4321/4000)⟩, (1369/12500), (4657/5000), (9011/25000), (2691/5000), (1369/12500), (4841/50000), (3106007283571/2800000000000), ⟨(2409472049/5000000000), (2444282197/5000000000)⟩, ⟨(-70319554525493/100000000000000), (10561743373237/20000000000000)⟩⟩,
   [⟨⟨(11/30), (103/280)⟩, [strip308Cell0, strip308Cell1, strip308Cell2]⟩]⟩

theorem strip308Box0_checked : strip308Box0.check 17 = true := by decide +kernel

def strip308Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip308Box0, strip308Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
