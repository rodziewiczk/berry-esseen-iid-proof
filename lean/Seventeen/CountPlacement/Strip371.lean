module

public import Seventeen.Cover.Strip371

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip371Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(53/120), (31/70)⟩, ⟨0, (1/2)⟩, strip371From0.certified 0 (by decide +kernel)⟩

def strip371Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(53/120), (31/70)⟩, ⟨(-1/2), 0⟩, strip371From0.certified 1 (by decide +kernel)⟩

def strip371Box0 : CountCover :=
  ⟨⟨⟨(53/120), (31/70)⟩, ⟨(-22427/25000), (18091/25000)⟩, (77/2000), (48703/50000), (30751/100000), (18569/50000), (3567/100000), (77/2000), (356909929933/350000000000), ⟨(2482927819/5000000000), (2494991983/5000000000)⟩, ⟨(-55955185202741/125000000000000), (45136899964453/125000000000000)⟩⟩,
   [⟨⟨(53/120), (31/70)⟩, [strip371Cell0, strip371Cell1]⟩]⟩

theorem strip371Box0_checked : strip371Box0.check 17 = true := by decide +kernel

def strip371Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip371Box0, strip371Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
