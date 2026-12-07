module

public import Eighteen.Cover.Strip300

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip300Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(5/14), (43/120)⟩, ⟨(-1/2), 0⟩, strip300From0.certified 0 (by decide +kernel)⟩

def strip300Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(5/14), (43/120)⟩, ⟨0, (1/2)⟩, strip300From0.certified 1 (by decide +kernel)⟩

def strip300Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(5/14), (43/120)⟩, ⟨(-1/2), 0⟩, strip300From0.certified 2 (by decide +kernel)⟩

def strip300Box0 : CountCover :=
  ⟨⟨⟨(5/14), (43/120)⟩, ⟨(-18099/12500), (2707/2500)⟩, (1101/10000), (2924/3125), (17741/50000), (2723/5000), (1101/10000), (1181/12500), (675862503599/600000000000), ⟨(4791574237/10000000000), (1214617281/2500000000)⟩, ⟨(-21983358168819/31250000000000), (3287968979667/6250000000000)⟩⟩,
   [⟨⟨(5/14), (43/120)⟩, [strip300Cell0, strip300Cell1, strip300Cell2]⟩]⟩

theorem strip300Box0_checked : strip300Box0.check 18 = true := by decide +kernel

def strip300Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip300Box0, strip300Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
