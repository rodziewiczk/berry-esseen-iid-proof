module

public import Eighteen.Cover.Strip398

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip398Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(199/420), (19/40)⟩, ⟨0, (1/2)⟩, strip398From0.certified 0 (by decide +kernel)⟩

def strip398Cell1 : CountRectangle :=
  ⟨1, 9, ⟨(199/420), (19/40)⟩, ⟨(-1/2), 0⟩, strip398From0.certified 1 (by decide +kernel)⟩

def strip398Box0 : CountCover :=
  ⟨⟨⟨(199/420), (19/40)⟩, ⟨(-32393/50000), (11381/20000)⟩, (13/1250), (49649/50000), (5923/20000), (1429/5000), (241/25000), (13/1250), (100375547947/100000000000), ⟨(4993135877/10000000000), (1249881939/2500000000)⟩, ⟨(-40487425650027/125000000000000), (14224906347759/50000000000000)⟩⟩,
   [⟨⟨(199/420), (19/40)⟩, [strip398Cell0, strip398Cell1]⟩]⟩

theorem strip398Box0_checked : strip398Box0.check 18 = true := by decide +kernel

def strip398Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip398Box0, strip398Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
