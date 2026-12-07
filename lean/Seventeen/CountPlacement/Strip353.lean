module

public import Seventeen.Cover.Strip353

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip353Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(353/840), (59/140)⟩, ⟨(-1/2), 0⟩, strip353From0.certified 0 (by decide +kernel)⟩

def strip353Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(353/840), (59/140)⟩, ⟨0, (1/2)⟩, strip353From0.certified 1 (by decide +kernel)⟩

def strip353Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(353/840), (59/140)⟩, ⟨(-1/2), 0⟩, strip353From0.certified 2 (by decide +kernel)⟩

def strip353Box0 : CountCover :=
  ⟨⟨⟨(353/840), (59/140)⟩, ⟨(-13117/12500), (81957/100000)⟩, (5601/100000), (48119/50000), (15831/50000), (42067/100000), (2691/50000), (5601/100000), (726309468901/700000000000), ⟨(2467985203/5000000000), (1242782253/2500000000)⟩, ⟨(-16301574812601/31250000000000), (101854705109121/250000000000000)⟩⟩,
   [⟨⟨(353/840), (59/140)⟩, [strip353Cell0, strip353Cell1, strip353Cell2]⟩]⟩

theorem strip353Box0_checked : strip353Box0.check 17 = true := by decide +kernel

def strip353Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip353Box0, strip353Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
