module

public import Step16.Cover.Strip394

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip394Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(197/420), (79/168)⟩, ⟨0, (1/2)⟩, strip394From0.certified 0 (by decide +kernel)⟩

def strip394Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(197/420), (79/168)⟩, ⟨(-1/2), 0⟩, strip394From0.certified 1 (by decide +kernel)⟩

def strip394Box0 : CountCover :=
  ⟨⟨⟨(197/420), (79/168)⟩, ⟨(-70411/100000), (1217/2000)⟩, (52/3125), (98771/100000), (30231/100000), (15351/50000), (1521/100000), (52/3125), (844473538231/840000000000), ⟨(77975161/156250000), (5001542053/10000000000)⟩, ⟨(-352163577493783/1000000000000000), (6086876678501/20000000000000)⟩⟩,
   [⟨⟨(197/420), (79/168)⟩, [strip394Cell0, strip394Cell1]⟩]⟩

theorem strip394Box0_checked : strip394Box0.check 16 = true := by decide +kernel

def strip394Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip394Box0, strip394Box0_checked⟩]

end Sharp.Step16.CountPlacement
