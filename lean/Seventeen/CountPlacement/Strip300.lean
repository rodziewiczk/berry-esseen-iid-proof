module

public import Seventeen.Cover.Strip300

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip300Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(5/14), (43/120)⟩, ⟨(1/4), (1/2)⟩, strip300From0.certified 0 (by decide +kernel)⟩

def strip300Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(5/14), (43/120)⟩, ⟨(-1/2), 0⟩, strip300From0.certified 1 (by decide +kernel)⟩

def strip300Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(5/14), (43/120)⟩, ⟨0, (1/4)⟩, strip300From0.certified 2 (by decide +kernel)⟩

def strip300Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(5/14), (43/120)⟩, ⟨(1/4), (1/2)⟩, strip300From0.certified 3 (by decide +kernel)⟩

def strip300Cell4 : CountRectangle :=
  ⟨4, 7, ⟨(5/14), (43/120)⟩, ⟨(-1/2), 0⟩, strip300From0.certified 4 (by decide +kernel)⟩

def strip300Box0 : CountCover :=
  ⟨⟨⟨(5/14), (43/120)⟩, ⟨(-152281/100000), (22841/20000)⟩, (12381/100000), (46211/50000), (37497/100000), (14163/25000), (12381/100000), (2639/25000), (675862503599/600000000000), ⟨(4791574237/10000000000), (608807103/1250000000)⟩, ⟨(-92709754451943/125000000000000), (13905763039623/25000000000000)⟩⟩,
   [⟨⟨(5/14), (43/120)⟩, [strip300Cell0, strip300Cell1, strip300Cell2, strip300Cell3, strip300Cell4]⟩]⟩

theorem strip300Box0_checked : strip300Box0.check 17 = true := by decide +kernel

def strip300Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip300Box0, strip300Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
