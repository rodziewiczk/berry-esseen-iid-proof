module

public import Seventeen.Cover.Strip336

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip336Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(2/5), (337/840)⟩, ⟨0, (1/2)⟩, strip336From0.certified 0 (by decide +kernel)⟩

def strip336Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(2/5), (337/840)⟩, ⟨(-1/2), 0⟩, strip336From0.certified 1 (by decide +kernel)⟩

def strip336Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(2/5), (337/840)⟩, ⟨0, (1/2)⟩, strip336From0.certified 2 (by decide +kernel)⟩

def strip336Box0 : CountCover :=
  ⟨⟨⟨(2/5), (337/840)⟩, ⟨(-29813/25000), (45601/50000)⟩, (3627/50000), (23781/25000), (16441/50000), (46437/100000), (3627/50000), (3583/50000), (741969765191/700000000000), ⟨(979795897/2000000000), (4944731913/10000000000)⟩, ⟨(-147417292522269/250000000000000), (225484719964713/500000000000000)⟩⟩,
   [⟨⟨(2/5), (337/840)⟩, [strip336Cell0, strip336Cell1, strip336Cell2]⟩]⟩

theorem strip336Box0_checked : strip336Box0.check 17 = true := by decide +kernel

def strip336Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip336Box0, strip336Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
