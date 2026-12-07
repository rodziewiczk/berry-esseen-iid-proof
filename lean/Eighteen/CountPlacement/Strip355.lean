module

public import Eighteen.Cover.Strip355

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip355Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(71/168), (89/210)⟩, ⟨0, (1/2)⟩, strip355From0.certified 0 (by decide +kernel)⟩

def strip355Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(71/168), (89/210)⟩, ⟨(-1/2), 0⟩, strip355From0.certified 1 (by decide +kernel)⟩

def strip355Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(71/168), (89/210)⟩, ⟨0, (1/2)⟩, strip355From0.certified 2 (by decide +kernel)⟩

def strip355Box0 : CountCover :=
  ⟨⟨⟨(71/168), (89/210)⟩, ⟨(-101461/100000), (39679/50000)⟩, (5199/100000), (96683/100000), (31021/100000), (10209/25000), (4979/100000), (5199/100000), (2174152015267/2100000000000), ⟨(617469873/1250000000), (4970747879/10000000000)⟩, ⟨(-504337050551219/1000000000000000), (197234305090841/500000000000000)⟩⟩,
   [⟨⟨(71/168), (89/210)⟩, [strip355Cell0, strip355Cell1, strip355Cell2]⟩]⟩

theorem strip355Box0_checked : strip355Box0.check 18 = true := by decide +kernel

def strip355Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip355Box0, strip355Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
