module

public import Eighteen.Cover.Strip353

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip353Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(353/840), (59/140)⟩, ⟨0, (1/2)⟩, strip353From0.certified 0 (by decide +kernel)⟩

def strip353Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(353/840), (59/140)⟩, ⟨(-1/2), 0⟩, strip353From0.certified 1 (by decide +kernel)⟩

def strip353Box0 : CountCover :=
  ⟨⟨⟨(353/840), (59/140)⟩, ⟨(-51523/50000), (80361/100000)⟩, (168/3125), (96567/100000), (31101/100000), (2067/5000), (5173/100000), (168/3125), (726309468901/700000000000), ⟨(2467985203/5000000000), (1242007441/2500000000)⟩, ⟨(-63991949382643/125000000000000), (99808959966201/250000000000000)⟩⟩,
   [⟨⟨(353/840), (59/140)⟩, [strip353Cell0, strip353Cell1]⟩]⟩

theorem strip353Box0_checked : strip353Box0.check 18 = true := by decide +kernel

def strip353Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip353Box0, strip353Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
