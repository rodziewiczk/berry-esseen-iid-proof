module

public import Eighteen.Cover.Strip325

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip325Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(65/168), (163/420)⟩, ⟨0, (1/2)⟩, strip325From0.certified 0 (by decide +kernel)⟩

def strip325Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(65/168), (163/420)⟩, ⟨(-1/2), 0⟩, strip325From0.certified 1 (by decide +kernel)⟩

def strip325Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(65/168), (163/420)⟩, ⟨0, (1/2)⟩, strip325From0.certified 2 (by decide +kernel)⟩

def strip325Box0 : CountCover :=
  ⟨⟨⟨(65/168), (163/420)⟩, ⟨(-6253/5000), (11827/12500)⟩, (4033/50000), (94979/100000), (16459/50000), (48141/100000), (4033/50000), (7671/100000), (2262585705487/2100000000000), ⟨(974083091/2000000000), (153716471/312500000)⟩, ⟨(-961189093163/1562500000000), (1818004702517/3906250000000)⟩⟩,
   [⟨⟨(65/168), (163/420)⟩, [strip325Cell0, strip325Cell1, strip325Cell2]⟩]⟩

theorem strip325Box0_checked : strip325Box0.check 18 = true := by decide +kernel

def strip325Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip325Box0, strip325Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
