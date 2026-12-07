module

public import Seventeen.Cover.Strip345

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip345Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(23/56), (173/420)⟩, ⟨0, (1/2)⟩, strip345From0.certified 0 (by decide +kernel)⟩

def strip345Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(23/56), (173/420)⟩, ⟨(-1/2), 0⟩, strip345From0.certified 1 (by decide +kernel)⟩

def strip345Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(23/56), (173/420)⟩, ⟨0, (1/2)⟩, strip345From0.certified 2 (by decide +kernel)⟩

def strip345Box0 : CountCover :=
  ⟨⟨⟨(23/56), (173/420)⟩, ⟨(-111631/100000), (86257/100000)⟩, (1269/20000), (95717/100000), (32187/100000), (883/2000), (6239/100000), (1269/20000), (146640055257/140000000000), ⟨(2459817377/5000000000), (2479776109/5000000000)⟩, ⟨(-276819886823779/500000000000000), (213898047834013/500000000000000)⟩⟩,
   [⟨⟨(23/56), (173/420)⟩, [strip345Cell0, strip345Cell1, strip345Cell2]⟩]⟩

theorem strip345Box0_checked : strip345Box0.check 17 = true := by decide +kernel

def strip345Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip345Box0, strip345Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
