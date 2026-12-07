module

public import Eighteen.Cover.Strip380

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip380Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(19/42), (127/280)⟩, ⟨(-1/2), 0⟩, strip380From0.certified 0 (by decide +kernel)⟩

def strip380Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(19/42), (127/280)⟩, ⟨0, (1/2)⟩, strip380From0.certified 1 (by decide +kernel)⟩

def strip380Box0 : CountCover :=
  ⟨⟨⟨(19/42), (127/280)⟩, ⟨(-40367/50000), (2663/4000)⟩, (113/4000), (98173/100000), (30041/100000), (8507/25000), (13/500), (113/4000), (405199668271/400000000000), ⟨(4977272609/10000000000), (4994134883/10000000000)⟩, ⟨(-201598242822061/500000000000000), (13299381193429/40000000000000)⟩⟩,
   [⟨⟨(19/42), (127/280)⟩, [strip380Cell0, strip380Cell1]⟩]⟩

theorem strip380Box0_checked : strip380Box0.check 18 = true := by decide +kernel

def strip380Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip380Box0, strip380Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
