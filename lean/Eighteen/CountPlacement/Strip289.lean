module

public import Eighteen.Cover.Strip289

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip289Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(289/840), (29/84)⟩, ⟨0, (1/2)⟩, strip289From0.certified 0 (by decide +kernel)⟩

def strip289Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(289/840), (29/84)⟩, ⟨(-1/2), 0⟩, strip289From0.certified 1 (by decide +kernel)⟩

def strip289Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(289/840), (29/84)⟩, ⟨0, (1/4)⟩, strip289From0.certified 2 (by decide +kernel)⟩

def strip289Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(289/840), (29/84)⟩, ⟨(1/4), (1/2)⟩, strip289From0.certified 3 (by decide +kernel)⟩

def strip289Cell4 : CountRectangle :=
  ⟨4, 7, ⟨(289/840), (29/84)⟩, ⟨(-1/2), 0⟩, strip289From0.certified 4 (by decide +kernel)⟩

def strip289Box0 : CountCover :=
  ⟨⟨⟨(289/840), (29/84)⟩, ⟨(-154061/100000), (28773/25000)⟩, (2507/20000), (9289/10000), (9263/25000), (2307/4000), (2507/20000), (10229/100000), (242003426219/210000000000), ⟨(4750566859/10000000000), (4827138301/10000000000)⟩, ⟨(-743673753790361/1000000000000000), (138891250334673/250000000000000)⟩⟩,
   [⟨⟨(289/840), (29/84)⟩, [strip289Cell0, strip289Cell1, strip289Cell2, strip289Cell3, strip289Cell4]⟩]⟩

theorem strip289Box0_checked : strip289Box0.check 18 = true := by decide +kernel

def strip289Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip289Box0, strip289Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
