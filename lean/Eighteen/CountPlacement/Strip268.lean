module

public import Eighteen.Cover.Strip268

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip268Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(67/210), (269/840)⟩, ⟨(-1/2), 0⟩, strip268From0.certified 0 (by decide +kernel)⟩

def strip268Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(67/210), (269/840)⟩, ⟨0, (1/16)⟩, strip268From0.certified 1 (by decide +kernel)⟩

def strip268Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(67/210), (179/560)⟩, ⟨(1/16), (1/8)⟩, strip268From0.certified 2 (by decide +kernel)⟩

def strip268Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(179/560), (269/840)⟩, ⟨(1/16), (1/8)⟩, strip268From0.certified 3 (by decide +kernel)⟩

def strip268Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(67/210), (179/560)⟩, ⟨(1/8), (3/16)⟩, strip268From0.certified 4 (by decide +kernel)⟩

def strip268Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(179/560), (269/840)⟩, ⟨(1/8), (3/16)⟩, strip268From0.certified 5 (by decide +kernel)⟩

def strip268Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(67/210), (179/560)⟩, ⟨(-13/16), (-3/4)⟩, strip268From0.certified 6 (by decide +kernel)⟩

def strip268Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(179/560), (269/840)⟩, ⟨(-13/16), (-3/4)⟩, strip268From0.certified 7 (by decide +kernel)⟩

def strip268Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(67/210), (269/840)⟩, ⟨(-3/4), (-1/2)⟩, strip268From0.certified 8 (by decide +kernel)⟩

def strip268Cell9 : CountRectangle :=
  ⟨9, 6, ⟨(67/210), (269/840)⟩, ⟨(-1/2), 0⟩, strip268From0.certified 9 (by decide +kernel)⟩

def strip268Cell10 : CountRectangle :=
  ⟨10, 6, ⟨(67/210), (269/840)⟩, ⟨0, (1/4)⟩, strip268From0.certified 10 (by decide +kernel)⟩

def strip268Cell11 : CountRectangle :=
  ⟨11, 6, ⟨(67/210), (269/840)⟩, ⟨(1/4), (1/2)⟩, strip268From0.certified 11 (by decide +kernel)⟩

def strip268Box0 : CountCover :=
  ⟨⟨⟨(67/210), (269/840)⟩, ⟨(-176193/100000), (26487/20000)⟩, (417/2500), (22773/25000), (41839/100000), (16269/25000), (417/2500), (12203/100000), (242034917953/200000000000), ⟨(4661075367/10000000000), (2381975673/5000000000)⟩, ⟨(-419687439752889/500000000000000), (63091389650751/100000000000000)⟩⟩,
   [⟨⟨(67/210), (179/560)⟩, [strip268Cell0, strip268Cell1, strip268Cell2, strip268Cell4, strip268Cell6, strip268Cell8, strip268Cell9, strip268Cell10, strip268Cell11]⟩,
    ⟨⟨(179/560), (269/840)⟩, [strip268Cell0, strip268Cell1, strip268Cell3, strip268Cell5, strip268Cell7, strip268Cell8, strip268Cell9, strip268Cell10, strip268Cell11]⟩]⟩

theorem strip268Box0_checked : strip268Box0.check 18 = true := by decide +kernel

def strip268Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip268Box0, strip268Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
