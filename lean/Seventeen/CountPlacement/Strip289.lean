module

public import Seventeen.Cover.Strip289

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip289Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(289/840), (29/84)⟩, ⟨0, (1/8)⟩, strip289From0.certified 0 (by decide +kernel)⟩

def strip289Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(289/840), (193/560)⟩, ⟨(1/8), (5/32)⟩, strip289From0.certified 1 (by decide +kernel)⟩

def strip289Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(289/840), (193/560)⟩, ⟨(-27/32), (-13/16)⟩, strip289From0.certified 2 (by decide +kernel)⟩

def strip289Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(193/560), (29/84)⟩, ⟨(1/8), (5/32)⟩, strip289From0.certified 3 (by decide +kernel)⟩

def strip289Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(193/560), (29/84)⟩, ⟨(-27/32), (-13/16)⟩, strip289From0.certified 4 (by decide +kernel)⟩

def strip289Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(289/840), (29/84)⟩, ⟨(-13/16), (-3/4)⟩, strip289From0.certified 5 (by decide +kernel)⟩

def strip289Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(289/840), (29/84)⟩, ⟨(-3/4), (-1/2)⟩, strip289From0.certified 6 (by decide +kernel)⟩

def strip289Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(289/840), (29/84)⟩, ⟨(-1/2), 0⟩, strip289From0.certified 7 (by decide +kernel)⟩

def strip289Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(289/840), (29/84)⟩, ⟨0, (1/4)⟩, strip289From0.certified 8 (by decide +kernel)⟩

def strip289Cell9 : CountRectangle :=
  ⟨9, 6, ⟨(289/840), (29/84)⟩, ⟨(1/4), (1/2)⟩, strip289From0.certified 9 (by decide +kernel)⟩

def strip289Box0 : CountCover :=
  ⟨⟨⟨(289/840), (29/84)⟩, ⟨(-1349/800), (31681/25000)⟩, (7683/50000), (45457/50000), (40849/100000), (61699/100000), (7683/50000), (6201/50000), (242003426219/210000000000), ⟨(4750566859/10000000000), (969716611/2000000000)⟩, ⟨(-1308147708239/1600000000000), (30721591953091/50000000000000)⟩⟩,
   [⟨⟨(289/840), (193/560)⟩, [strip289Cell0, strip289Cell1, strip289Cell2, strip289Cell5, strip289Cell6, strip289Cell7, strip289Cell8, strip289Cell9]⟩,
    ⟨⟨(193/560), (29/84)⟩, [strip289Cell0, strip289Cell3, strip289Cell4, strip289Cell5, strip289Cell6, strip289Cell7, strip289Cell8, strip289Cell9]⟩]⟩

theorem strip289Box0_checked : strip289Box0.check 17 = true := by decide +kernel

def strip289Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip289Box0, strip289Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
