module

public import Step16.Cover.Strip356

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip356Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(89/210), (17/40)⟩, ⟨0, (1/2)⟩, strip356From0.certified 0 (by decide +kernel)⟩

def strip356Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(89/210), (17/40)⟩, ⟨(-1/2), 0⟩, strip356From0.certified 1 (by decide +kernel)⟩

def strip356Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(89/210), (17/40)⟩, ⟨0, (1/2)⟩, strip356From0.certified 2 (by decide +kernel)⟩

def strip356Box0 : CountCover :=
  ⟨⟨⟨(89/210), (17/40)⟩, ⟨(-52321/50000), (82233/100000)⟩, (223/4000), (96051/100000), (32149/100000), (21051/50000), (5311/100000), (223/4000), (51710047649/50000000000), ⟨(1235402291/2500000000), (4978547731/10000000000)⟩, ⟨(-260482595833651/500000000000000), (409400915563323/1000000000000000)⟩⟩,
   [⟨⟨(89/210), (17/40)⟩, [strip356Cell0, strip356Cell1, strip356Cell2]⟩]⟩

theorem strip356Box0_checked : strip356Box0.check 16 = true := by decide +kernel

def strip356Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip356Box0, strip356Box0_checked⟩]

end Sharp.Step16.CountPlacement
