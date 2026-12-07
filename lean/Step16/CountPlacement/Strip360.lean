module

public import Step16.Cover.Strip360

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip360Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(3/7), (361/840)⟩, ⟨0, (1/2)⟩, strip360From0.certified 0 (by decide +kernel)⟩

def strip360Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(3/7), (361/840)⟩, ⟨(-1/2), 0⟩, strip360From0.certified 1 (by decide +kernel)⟩

def strip360Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(3/7), (361/840)⟩, ⟨0, (1/2)⟩, strip360From0.certified 2 (by decide +kernel)⟩

def strip360Box0 : CountCover :=
  ⟨⟨⟨(3/7), (361/840)⟩, ⟨(-25277/25000), (79947/100000)⟩, (5161/100000), (12043/12500), (15929/50000), (20471/50000), (4873/100000), (5161/100000), (2883850060979/2800000000000), ⟨(4948716593/10000000000), (2491446543/5000000000)⟩, ⟨(-62976294267411/125000000000000), (199183676773221/500000000000000)⟩⟩,
   [⟨⟨(3/7), (361/840)⟩, [strip360Cell0, strip360Cell1, strip360Cell2]⟩]⟩

theorem strip360Box0_checked : strip360Box0.check 16 = true := by decide +kernel

def strip360Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip360Box0, strip360Box0_checked⟩]

end Sharp.Step16.CountPlacement
