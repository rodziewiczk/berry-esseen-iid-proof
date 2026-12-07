module

public import Seventeen.Cover.Strip286

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip286Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(143/420), (41/120)⟩, ⟨(-1/2), 0⟩, strip286From0.certified 0 (by decide +kernel)⟩

def strip286Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(143/420), (41/120)⟩, ⟨0, (1/16)⟩, strip286From0.certified 1 (by decide +kernel)⟩

def strip286Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(143/420), (191/560)⟩, ⟨(1/16), (3/32)⟩, strip286From0.certified 2 (by decide +kernel)⟩

def strip286Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(143/420), (229/672)⟩, ⟨(3/32), (1/8)⟩, strip286From0.certified 3 (by decide +kernel)⟩

def strip286Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(229/672), (191/560)⟩, ⟨(3/32), (1/8)⟩, strip286From0.certified 4 (by decide +kernel)⟩

def strip286Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(191/560), (41/120)⟩, ⟨(1/16), (1/8)⟩, strip286From0.certified 5 (by decide +kernel)⟩

def strip286Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(143/420), (229/672)⟩, ⟨(1/8), (5/32)⟩, strip286From0.certified 6 (by decide +kernel)⟩

def strip286Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(229/672), (191/560)⟩, ⟨(1/8), (5/32)⟩, strip286From0.certified 7 (by decide +kernel)⟩

def strip286Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(143/420), (229/672)⟩, ⟨(5/32), (3/16)⟩, strip286From0.certified 8 (by decide +kernel)⟩

def strip286Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(229/672), (191/560)⟩, ⟨(5/32), (3/16)⟩, strip286From0.certified 9 (by decide +kernel)⟩

def strip286Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(191/560), (1147/3360)⟩, ⟨(1/8), (5/32)⟩, strip286From0.certified 10 (by decide +kernel)⟩

def strip286Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(1147/3360), (41/120)⟩, ⟨(1/8), (5/32)⟩, strip286From0.certified 11 (by decide +kernel)⟩

def strip286Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(191/560), (1147/3360)⟩, ⟨(5/32), (3/16)⟩, strip286From0.certified 12 (by decide +kernel)⟩

def strip286Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(1147/3360), (41/120)⟩, ⟨(5/32), (3/16)⟩, strip286From0.certified 13 (by decide +kernel)⟩

def strip286Cell14 : CountRectangle :=
  ⟨14, 6, ⟨(143/420), (191/560)⟩, ⟨(-13/16), (-3/4)⟩, strip286From0.certified 14 (by decide +kernel)⟩

def strip286Cell15 : CountRectangle :=
  ⟨15, 6, ⟨(191/560), (41/120)⟩, ⟨(-13/16), (-3/4)⟩, strip286From0.certified 15 (by decide +kernel)⟩

def strip286Cell16 : CountRectangle :=
  ⟨16, 6, ⟨(143/420), (41/120)⟩, ⟨(-3/4), (-1/2)⟩, strip286From16.certified 0 (by decide +kernel)⟩

def strip286Cell17 : CountRectangle :=
  ⟨17, 6, ⟨(143/420), (41/120)⟩, ⟨(-1/2), 0⟩, strip286From16.certified 1 (by decide +kernel)⟩

def strip286Cell18 : CountRectangle :=
  ⟨18, 6, ⟨(143/420), (41/120)⟩, ⟨0, (1/4)⟩, strip286From16.certified 2 (by decide +kernel)⟩

def strip286Cell19 : CountRectangle :=
  ⟨19, 6, ⟨(143/420), (41/120)⟩, ⟨(1/4), (1/2)⟩, strip286From16.certified 3 (by decide +kernel)⟩

def strip286Box0 : CountCover :=
  ⟨⟨⟨(143/420), (41/120)⟩, ⟨(-10889/6250), (26223/20000)⟩, (8237/50000), (45169/50000), (8407/20000), (63327/100000), (8237/50000), (1309/10000), (695984180551/600000000000), ⟨(4738693429/10000000000), (2421885339/5000000000)⟩, ⟨(-26371909456371/31250000000000), (63509099244597/100000000000000)⟩⟩,
   [⟨⟨(143/420), (229/672)⟩, [strip286Cell0, strip286Cell1, strip286Cell2, strip286Cell3, strip286Cell6, strip286Cell8, strip286Cell14, strip286Cell16, strip286Cell17, strip286Cell18, strip286Cell19]⟩,
    ⟨⟨(229/672), (191/560)⟩, [strip286Cell0, strip286Cell1, strip286Cell2, strip286Cell4, strip286Cell7, strip286Cell9, strip286Cell14, strip286Cell16, strip286Cell17, strip286Cell18, strip286Cell19]⟩,
    ⟨⟨(191/560), (1147/3360)⟩, [strip286Cell0, strip286Cell1, strip286Cell5, strip286Cell10, strip286Cell12, strip286Cell15, strip286Cell16, strip286Cell17, strip286Cell18, strip286Cell19]⟩,
    ⟨⟨(1147/3360), (41/120)⟩, [strip286Cell0, strip286Cell1, strip286Cell5, strip286Cell11, strip286Cell13, strip286Cell15, strip286Cell16, strip286Cell17, strip286Cell18, strip286Cell19]⟩]⟩

theorem strip286Box0_checked : strip286Box0.check 17 = true := by decide +kernel

def strip286Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip286Box0, strip286Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
