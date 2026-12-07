module

public import Step16.Cover.Strip325

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip325Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(65/168), (163/420)⟩, ⟨(-1/2), 0⟩, strip325From0.certified 0 (by decide +kernel)⟩

def strip325Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(65/168), (163/420)⟩, ⟨0, (1/2)⟩, strip325From0.certified 1 (by decide +kernel)⟩

def strip325Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(65/168), (163/420)⟩, ⟨(-1/2), 0⟩, strip325From0.certified 2 (by decide +kernel)⟩

def strip325Box0 : CountCover :=
  ⟨⟨⟨(65/168), (163/420)⟩, ⟨(-6793/5000), (51609/50000)⟩, (4811/50000), (93421/100000), (35737/100000), (51171/100000), (4811/50000), (4541/50000), (2262585705487/2100000000000), ⟨(974083091/2000000000), (197379259/400000000)⟩, ⟨(-1340797306387/2000000000000), (10186546177731/20000000000000)⟩⟩,
   [⟨⟨(65/168), (163/420)⟩, [strip325Cell0, strip325Cell1, strip325Cell2]⟩]⟩

theorem strip325Box0_checked : strip325Box0.check 16 = true := by decide +kernel

def strip325Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip325Box0, strip325Box0_checked⟩]

end Sharp.Step16.CountPlacement
