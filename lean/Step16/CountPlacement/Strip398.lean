module

public import Step16.Cover.Strip398

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip398Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(199/420), (19/40)⟩, ⟨0, (1/2)⟩, strip398From0.certified 0 (by decide +kernel)⟩

def strip398Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(199/420), (19/40)⟩, ⟨(-1/2), 0⟩, strip398From0.certified 1 (by decide +kernel)⟩

def strip398Box0 : CountCover :=
  ⟨⟨⟨(199/420), (19/40)⟩, ⟨(-66639/100000), (58557/100000)⟩, (633/50000), (99053/100000), (15049/50000), (7349/25000), (1163/100000), (633/50000), (100375547947/100000000000), ⟨(4993135877/10000000000), (312603889/625000000)⟩, ⟨(-20831610559071/62500000000000), (18305145928173/62500000000000)⟩⟩,
   [⟨⟨(199/420), (19/40)⟩, [strip398Cell0, strip398Cell1]⟩]⟩

theorem strip398Box0_checked : strip398Box0.check 16 = true := by decide +kernel

def strip398Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip398Box0, strip398Box0_checked⟩]

end Sharp.Step16.CountPlacement
