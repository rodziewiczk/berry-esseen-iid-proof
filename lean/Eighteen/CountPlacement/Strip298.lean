module

public import Eighteen.Cover.Strip298

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip298Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(149/420), (299/840)⟩, ⟨(-1/2), 0⟩, strip298From0.certified 0 (by decide +kernel)⟩

def strip298Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(149/420), (299/840)⟩, ⟨0, (1/2)⟩, strip298From0.certified 1 (by decide +kernel)⟩

def strip298Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(149/420), (299/840)⟩, ⟨(-1/2), 0⟩, strip298From0.certified 2 (by decide +kernel)⟩

def strip298Box0 : CountCover :=
  ⟨⟨⟨(149/420), (299/840)⟩, ⟨(-14639/10000), (27357/25000)⟩, (352/3125), (93453/100000), (35737/100000), (5501/10000), (352/3125), (9579/100000), (633331505187/560000000000), ⟨(4784411099/10000000000), (30330733/62500000)⟩, ⟨(-444011600387/625000000000), (829757862681/1562500000000)⟩⟩,
   [⟨⟨(149/420), (299/840)⟩, [strip298Cell0, strip298Cell1, strip298Cell2]⟩]⟩

theorem strip298Box0_checked : strip298Box0.check 18 = true := by decide +kernel

def strip298Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip298Box0, strip298Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
