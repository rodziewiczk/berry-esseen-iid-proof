module

public import Seventeen.Cover.Strip298

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip298Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(149/420), (299/840)⟩, ⟨(1/4), (1/2)⟩, strip298From0.certified 0 (by decide +kernel)⟩

def strip298Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(149/420), (299/840)⟩, ⟨(-1/2), 0⟩, strip298From0.certified 1 (by decide +kernel)⟩

def strip298Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(149/420), (299/840)⟩, ⟨0, (1/4)⟩, strip298From0.certified 2 (by decide +kernel)⟩

def strip298Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(149/420), (299/840)⟩, ⟨(1/4), (1/2)⟩, strip298From0.certified 3 (by decide +kernel)⟩

def strip298Cell4 : CountRectangle :=
  ⟨4, 7, ⟨(149/420), (299/840)⟩, ⟨(-1/2), 0⟩, strip298From0.certified 4 (by decide +kernel)⟩

def strip298Box0 : CountCover :=
  ⟨⟨⟨(149/420), (299/840)⟩, ⟨(-154633/100000), (28989/25000)⟩, (12793/100000), (92217/100000), (37951/100000), (14347/25000), (12793/100000), (27/250), (633331505187/560000000000), ⟨(4784411099/10000000000), (4865959079/10000000000)⟩, ⟨(-752437850263007/1000000000000000), (141059287741131/250000000000000)⟩⟩,
   [⟨⟨(149/420), (299/840)⟩, [strip298Cell0, strip298Cell1, strip298Cell2, strip298Cell3, strip298Cell4]⟩]⟩

theorem strip298Box0_checked : strip298Box0.check 17 = true := by decide +kernel

def strip298Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip298Box0, strip298Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
