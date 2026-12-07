module

public import Seventeen.Cover.Strip355

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip355Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(71/168), (89/210)⟩, ⟨(-1/2), 0⟩, strip355From0.certified 0 (by decide +kernel)⟩

def strip355Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(71/168), (89/210)⟩, ⟨0, (1/2)⟩, strip355From0.certified 1 (by decide +kernel)⟩

def strip355Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(71/168), (89/210)⟩, ⟨(-1/2), 0⟩, strip355From0.certified 2 (by decide +kernel)⟩

def strip355Box0 : CountCover :=
  ⟨⟨⟨(71/168), (89/210)⟩, ⟨(-413/400), (16173/20000)⟩, (5403/100000), (96369/100000), (15769/50000), (10383/25000), (1293/25000), (5403/100000), (2174152015267/2100000000000), ⟨(617469873/1250000000), (38856743/78125000)⟩, ⟨(-16047834859/31250000000), (628430104539/1562500000000)⟩⟩,
   [⟨⟨(71/168), (89/210)⟩, [strip355Cell0, strip355Cell1, strip355Cell2]⟩]⟩

theorem strip355Box0_checked : strip355Box0.check 17 = true := by decide +kernel

def strip355Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip355Box0, strip355Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
