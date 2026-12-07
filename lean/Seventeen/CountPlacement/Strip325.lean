module

public import Seventeen.Cover.Strip325

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip325Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(65/168), (163/420)⟩, ⟨(-1/2), 0⟩, strip325From0.certified 0 (by decide +kernel)⟩

def strip325Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(65/168), (163/420)⟩, ⟨0, (1/2)⟩, strip325From0.certified 1 (by decide +kernel)⟩

def strip325Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(65/168), (163/420)⟩, ⟨(-1/2), 0⟩, strip325From0.certified 2 (by decide +kernel)⟩

def strip325Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(65/168), (163/420)⟩, ⟨0, (1/2)⟩, strip325From0.certified 3 (by decide +kernel)⟩

def strip325Box0 : CountCover :=
  ⟨⟨⟨(65/168), (163/420)⟩, ⟨(-128581/100000), (487/500)⟩, (8581/100000), (5899/6250), (4239/12500), (49179/100000), (8581/100000), (4067/50000), (2262585705487/2100000000000), ⟨(974083091/2000000000), (123117061/250000000)⟩, ⟨(-15830514820441/25000000000000), (59958008707/125000000000)⟩⟩,
   [⟨⟨(65/168), (163/420)⟩, [strip325Cell0, strip325Cell1, strip325Cell2, strip325Cell3]⟩]⟩

theorem strip325Box0_checked : strip325Box0.check 17 = true := by decide +kernel

def strip325Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip325Box0, strip325Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
