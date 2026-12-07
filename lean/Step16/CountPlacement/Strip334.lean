module

public import Step16.Cover.Strip334

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip334Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(167/420), (67/168)⟩, ⟨(-1/2), 0⟩, strip334From0.certified 0 (by decide +kernel)⟩

def strip334Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(167/420), (67/168)⟩, ⟨0, (1/2)⟩, strip334From0.certified 1 (by decide +kernel)⟩

def strip334Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(167/420), (67/168)⟩, ⟨(-1/2), 0⟩, strip334From0.certified 2 (by decide +kernel)⟩

def strip334Box0 : CountCover :=
  ⟨⟨⟨(167/420), (67/168)⟩, ⟨(-124921/100000), (9549/10000)⟩, (401/5000), (47173/50000), (34131/100000), (24073/50000), (401/5000), (1569/20000), (357152507189/336000000000), ⟨(4894059057/10000000000), (989490753/2000000000)⟩, ⟨(-123608174355513/200000000000000), (9448647200397/20000000000000)⟩⟩,
   [⟨⟨(167/420), (67/168)⟩, [strip334Cell0, strip334Cell1, strip334Cell2]⟩]⟩

theorem strip334Box0_checked : strip334Box0.check 16 = true := by decide +kernel

def strip334Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip334Box0, strip334Box0_checked⟩]

end Sharp.Step16.CountPlacement
