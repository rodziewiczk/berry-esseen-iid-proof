module

public import Eighteen.Cover.Strip336

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip336Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(2/5), (337/840)⟩, ⟨(-1/2), 0⟩, strip336From0.certified 0 (by decide +kernel)⟩

def strip336Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(2/5), (337/840)⟩, ⟨0, (1/2)⟩, strip336From0.certified 1 (by decide +kernel)⟩

def strip336Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(2/5), (337/840)⟩, ⟨(-1/2), 0⟩, strip336From0.certified 2 (by decide +kernel)⟩

def strip336Box0 : CountCover :=
  ⟨⟨⟨(2/5), (337/840)⟩, ⟨(-116467/100000), (5561/6250)⟩, (1379/20000), (19119/20000), (16049/50000), (5689/12500), (1379/20000), (341/5000), (741969765191/700000000000), ⟨(979795897/2000000000), (123507903/250000000)⟩, ⟨(-14384594938701/25000000000000), (686827448583/1562500000000)⟩⟩,
   [⟨⟨(2/5), (337/840)⟩, [strip336Cell0, strip336Cell1, strip336Cell2]⟩]⟩

theorem strip336Box0_checked : strip336Box0.check 18 = true := by decide +kernel

def strip336Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip336Box0, strip336Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
