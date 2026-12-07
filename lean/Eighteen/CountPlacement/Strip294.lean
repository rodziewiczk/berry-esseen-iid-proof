module

public import Eighteen.Cover.Strip294

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip294Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(7/20), (59/168)⟩, ⟨(-1/2), 0⟩, strip294From0.certified 0 (by decide +kernel)⟩

def strip294Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(7/20), (59/168)⟩, ⟨0, (1/4)⟩, strip294From0.certified 1 (by decide +kernel)⟩

def strip294Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(7/20), (59/168)⟩, ⟨(1/4), (1/2)⟩, strip294From0.certified 2 (by decide +kernel)⟩

def strip294Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(7/20), (59/168)⟩, ⟨(-1/2), 0⟩, strip294From0.certified 3 (by decide +kernel)⟩

def strip294Box0 : CountCover :=
  ⟨⟨⟨(7/20), (59/168)⟩, ⟨(-149751/100000), (11189/10000)⟩, (2363/20000), (11651/12500), (9071/25000), (5617/10000), (2363/20000), (1973/20000), (957808110673/840000000000), ⟨(4769696007/10000000000), (2420844969/5000000000)⟩, ⟨(-362523954952719/500000000000000), (27086834358141/50000000000000)⟩⟩,
   [⟨⟨(7/20), (59/168)⟩, [strip294Cell0, strip294Cell1, strip294Cell2, strip294Cell3]⟩]⟩

theorem strip294Box0_checked : strip294Box0.check 18 = true := by decide +kernel

def strip294Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip294Box0, strip294Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
