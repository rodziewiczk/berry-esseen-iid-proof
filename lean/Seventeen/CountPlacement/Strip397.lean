module

public import Seventeen.Cover.Strip397

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip397Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(397/840), (199/420)⟩, ⟨(-1/2), 0⟩, strip397From0.certified 0 (by decide +kernel)⟩

def strip397Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(397/840), (199/420)⟩, ⟨0, (1/2)⟩, strip397From0.certified 1 (by decide +kernel)⟩

def strip397Box0 : CountCover :=
  ⟨⟨⟨(397/840), (199/420)⟩, ⟨(-66549/100000), (58207/100000)⟩, (311/25000), (1239/1250), (5971/20000), (14637/50000), (573/50000), (311/25000), (2108656720081/2100000000000), ⟨(998499441/2000000000), (625057277/1250000000)⟩, ⟨(-41596936727073/125000000000000), (36382708922339/125000000000000)⟩⟩,
   [⟨⟨(397/840), (199/420)⟩, [strip397Cell0, strip397Cell1]⟩]⟩

theorem strip397Box0_checked : strip397Box0.check 17 = true := by decide +kernel

def strip397Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip397Box0, strip397Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
