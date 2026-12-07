module

public import Eighteen.Cover.Strip314

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip314Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(157/420), (3/8)⟩, ⟨0, (1/2)⟩, strip314From0.certified 0 (by decide +kernel)⟩

def strip314Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(157/420), (3/8)⟩, ⟨(-1/2), 0⟩, strip314From0.certified 1 (by decide +kernel)⟩

def strip314Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(157/420), (3/8)⟩, ⟨0, (1/2)⟩, strip314From0.certified 2 (by decide +kernel)⟩

def strip314Box0 : CountCover :=
  ⟨⟨⟨(157/420), (3/8)⟩, ⟨(-2671/2000), (100341/100000)⟩, (9287/100000), (23593/25000), (16939/50000), (50659/100000), (9287/100000), (8449/100000), (87787622511/80000000000), ⟨(4838139763/10000000000), (4894225623/10000000000)⟩, ⟨(-13072476639033/20000000000000), (491091493237443/1000000000000000)⟩⟩,
   [⟨⟨(157/420), (3/8)⟩, [strip314Cell0, strip314Cell1, strip314Cell2]⟩]⟩

theorem strip314Box0_checked : strip314Box0.check 18 = true := by decide +kernel

def strip314Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip314Box0, strip314Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
