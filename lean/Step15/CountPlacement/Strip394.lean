module

public import Step15.Cover.Strip394

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip394Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(197/420), (79/168)⟩, ⟨(-1/2), 0⟩, strip394From0.certified 0 (by decide +kernel)⟩

def strip394Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(197/420), (79/168)⟩, ⟨0, (1/2)⟩, strip394From0.certified 1 (by decide +kernel)⟩

def strip394Box0 : CountCover :=
  ⟨⟨⟨(197/420), (79/168)⟩, ⟨(-2243/3125), (31033/50000)⟩, (1813/100000), (49293/50000), (1223/4000), (7823/25000), (1647/100000), (1813/100000), (844473538231/840000000000), ⟨(77975161/156250000), (1000645583/2000000000)⟩, ⟨(-2244448042669/6250000000000), (31053034377239/100000000000000)⟩⟩,
   [⟨⟨(197/420), (79/168)⟩, [strip394Cell0, strip394Cell1]⟩]⟩

theorem strip394Box0_checked : strip394Box0.check 15 = true := by decide +kernel

def strip394Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip394Box0, strip394Box0_checked⟩]

end Sharp.Step15.CountPlacement
