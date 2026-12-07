module

public import Eighteen.Cover.Strip286

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip286Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(143/420), (41/120)⟩, ⟨(1/4), (1/2)⟩, strip286From0.certified 0 (by decide +kernel)⟩

def strip286Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(143/420), (41/120)⟩, ⟨(-1/2), 0⟩, strip286From0.certified 1 (by decide +kernel)⟩

def strip286Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(143/420), (41/120)⟩, ⟨0, (1/4)⟩, strip286From0.certified 2 (by decide +kernel)⟩

def strip286Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(143/420), (41/120)⟩, ⟨(1/4), (1/2)⟩, strip286From0.certified 3 (by decide +kernel)⟩

def strip286Cell4 : CountRectangle :=
  ⟨4, 7, ⟨(143/420), (41/120)⟩, ⟨(-1/2), 0⟩, strip286From0.certified 4 (by decide +kernel)⟩

def strip286Box0 : CountCover :=
  ⟨⟨⟨(143/420), (41/120)⟩, ⟨(-78359/50000), (58543/50000)⟩, (3249/25000), (23173/25000), (37597/100000), (11721/20000), (3249/25000), (5223/50000), (695984180551/600000000000), ⟨(4738693429/10000000000), (37642191/78125000)⟩, ⟨(-2949604444569/3906250000000), (2203686787713/3906250000000)⟩⟩,
   [⟨⟨(143/420), (41/120)⟩, [strip286Cell0, strip286Cell1, strip286Cell2, strip286Cell3, strip286Cell4]⟩]⟩

theorem strip286Box0_checked : strip286Box0.check 18 = true := by decide +kernel

def strip286Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip286Box0, strip286Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
