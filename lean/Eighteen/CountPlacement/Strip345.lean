module

public import Eighteen.Cover.Strip345

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip345Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(23/56), (173/420)⟩, ⟨(-1/2), 0⟩, strip345From0.certified 0 (by decide +kernel)⟩

def strip345Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(23/56), (173/420)⟩, ⟨0, (1/2)⟩, strip345From0.certified 1 (by decide +kernel)⟩

def strip345Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(23/56), (173/420)⟩, ⟨(-1/2), 0⟩, strip345From0.certified 2 (by decide +kernel)⟩

def strip345Box0 : CountCover :=
  ⟨⟨⟨(23/56), (173/420)⟩, ⟨(-54679/50000), (42211/50000)⟩, (6079/100000), (19221/20000), (31551/100000), (10837/25000), (239/4000), (6079/100000), (146640055257/140000000000), ⟨(2459817377/5000000000), (991194131/2000000000)⟩, ⟨(-54197503888949/100000000000000), (41839295463641/100000000000000)⟩⟩,
   [⟨⟨(23/56), (173/420)⟩, [strip345Cell0, strip345Cell1, strip345Cell2]⟩]⟩

theorem strip345Box0_checked : strip345Box0.check 18 = true := by decide +kernel

def strip345Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip345Box0, strip345Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
