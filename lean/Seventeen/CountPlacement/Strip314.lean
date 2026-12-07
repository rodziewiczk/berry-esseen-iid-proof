module

public import Seventeen.Cover.Strip314

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip314Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(157/420), (3/8)⟩, ⟨(-1/2), 0⟩, strip314From0.certified 0 (by decide +kernel)⟩

def strip314Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(157/420), (3/8)⟩, ⟨0, (1/2)⟩, strip314From0.certified 1 (by decide +kernel)⟩

def strip314Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(157/420), (3/8)⟩, ⟨(-1/2), 0⟩, strip314From0.certified 2 (by decide +kernel)⟩

def strip314Box0 : CountCover :=
  ⟨⟨⟨(157/420), (3/8)⟩, ⟨(-34543/25000), (51991/50000)⟩, (10043/100000), (93609/100000), (8789/25000), (25981/50000), (10043/100000), (1137/12500), (87787622511/80000000000), ⟨(4838139763/10000000000), (153183231/312500000)⟩, ⟨(-5291408348433/7812500000000), (7964149362921/15625000000000)⟩⟩,
   [⟨⟨(157/420), (3/8)⟩, [strip314Cell0, strip314Cell1, strip314Cell2]⟩]⟩

theorem strip314Box0_checked : strip314Box0.check 17 = true := by decide +kernel

def strip314Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip314Box0, strip314Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
