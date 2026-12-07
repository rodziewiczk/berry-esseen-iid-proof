module

public import Seventeen.Cover.Strip294

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip294Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(7/20), (59/168)⟩, ⟨0, (1/4)⟩, strip294From0.certified 0 (by decide +kernel)⟩

def strip294Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(7/20), (59/168)⟩, ⟨(1/4), (1/2)⟩, strip294From0.certified 1 (by decide +kernel)⟩

def strip294Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(7/20), (59/168)⟩, ⟨(-1/2), 0⟩, strip294From0.certified 2 (by decide +kernel)⟩

def strip294Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(7/20), (59/168)⟩, ⟨0, (1/4)⟩, strip294From0.certified 3 (by decide +kernel)⟩

def strip294Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(7/20), (59/168)⟩, ⟨(1/4), (1/2)⟩, strip294From0.certified 4 (by decide +kernel)⟩

def strip294Cell5 : CountRectangle :=
  ⟨5, 7, ⟨(7/20), (59/168)⟩, ⟨(-1/2), 0⟩, strip294From0.certified 5 (by decide +kernel)⟩

def strip294Box0 : CountCover :=
  ⟨⟨⟨(7/20), (59/168)⟩, ⟨(-160099/100000), (120123/100000)⟩, (551/4000), (3669/4000), (39047/100000), (11819/20000), (551/4000), (11411/100000), (957808110673/840000000000), ⟨(4769696007/10000000000), (4857557687/10000000000)⟩, ⟨(-777690128131013/1000000000000000), (583504402035501/1000000000000000)⟩⟩,
   [⟨⟨(7/20), (59/168)⟩, [strip294Cell0, strip294Cell1, strip294Cell2, strip294Cell3, strip294Cell4, strip294Cell5]⟩]⟩

theorem strip294Box0_checked : strip294Box0.check 17 = true := by decide +kernel

def strip294Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip294Box0, strip294Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
