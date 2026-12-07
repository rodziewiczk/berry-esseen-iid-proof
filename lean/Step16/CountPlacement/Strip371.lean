module

public import Step16.Cover.Strip371

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip371Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(53/120), (31/70)⟩, ⟨(-1/2), 0⟩, strip371From0.certified 0 (by decide +kernel)⟩

def strip371Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(53/120), (31/70)⟩, ⟨0, (1/2)⟩, strip371From0.certified 1 (by decide +kernel)⟩

def strip371Box0 : CountCover :=
  ⟨⟨⟨(53/120), (31/70)⟩, ⟨(-22837/25000), (3689/5000)⟩, (126/3125), (97137/100000), (1249/4000), (37813/100000), (3723/100000), (126/3125), (356909929933/350000000000), ⟨(2482927819/5000000000), (78008459/156250000)⟩, ⟨(-1781479178183/3906250000000), (287773205251/781250000000)⟩⟩,
   [⟨⟨(53/120), (31/70)⟩, [strip371Cell0, strip371Cell1]⟩]⟩

theorem strip371Box0_checked : strip371Box0.check 16 = true := by decide +kernel

def strip371Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip371Box0, strip371Box0_checked⟩]

end Sharp.Step16.CountPlacement
