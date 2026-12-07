module

public import Step16.Cover.Strip286

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip286Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(143/420), (41/120)⟩, ⟨(-1/2), 0⟩, strip286From0.certified 0 (by decide +kernel)⟩

def strip286Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(143/420), (41/120)⟩, ⟨0, (1/4)⟩, strip286From0.certified 1 (by decide +kernel)⟩

def strip286Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(143/420), (191/560)⟩, ⟨(1/16), (1/8)⟩, strip286From0.certified 2 (by decide +kernel)⟩

def strip286Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(191/560), (41/120)⟩, ⟨(1/16), (1/8)⟩, strip286From0.certified 3 (by decide +kernel)⟩

def strip286Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(143/420), (229/672)⟩, ⟨(1/8), (5/32)⟩, strip286From0.certified 4 (by decide +kernel)⟩

def strip286Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(229/672), (191/560)⟩, ⟨(1/8), (5/32)⟩, strip286From0.certified 5 (by decide +kernel)⟩

def strip286Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(143/420), (229/672)⟩, ⟨(-27/32), (-13/16)⟩, strip286From0.certified 6 (by decide +kernel)⟩

def strip286Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(229/672), (191/560)⟩, ⟨(-27/32), (-13/16)⟩, strip286From0.certified 7 (by decide +kernel)⟩

def strip286Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(191/560), (1147/3360)⟩, ⟨(1/8), (5/32)⟩, strip286From0.certified 8 (by decide +kernel)⟩

def strip286Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(1147/3360), (41/120)⟩, ⟨(1/8), (5/32)⟩, strip286From0.certified 9 (by decide +kernel)⟩

def strip286Cell10 : CountRectangle :=
  ⟨10, 6, ⟨(191/560), (1147/3360)⟩, ⟨(-27/32), (-13/16)⟩, strip286From0.certified 10 (by decide +kernel)⟩

def strip286Cell11 : CountRectangle :=
  ⟨11, 6, ⟨(1147/3360), (41/120)⟩, ⟨(-27/32), (-13/16)⟩, strip286From0.certified 11 (by decide +kernel)⟩

def strip286Cell12 : CountRectangle :=
  ⟨12, 6, ⟨(143/420), (41/120)⟩, ⟨(-13/16), (-3/4)⟩, strip286From0.certified 12 (by decide +kernel)⟩

def strip286Cell13 : CountRectangle :=
  ⟨13, 6, ⟨(143/420), (41/120)⟩, ⟨(-3/4), (-1/2)⟩, strip286From0.certified 13 (by decide +kernel)⟩

def strip286Cell14 : CountRectangle :=
  ⟨14, 6, ⟨(143/420), (41/120)⟩, ⟨(-1/2), 0⟩, strip286From0.certified 14 (by decide +kernel)⟩

def strip286Cell15 : CountRectangle :=
  ⟨15, 6, ⟨(143/420), (41/120)⟩, ⟨(-1/2), 0⟩, strip286From0.certified 15 (by decide +kernel)⟩

def strip286Cell16 : CountRectangle :=
  ⟨16, 6, ⟨(5465319172761431/16000000000000000), (41/120)⟩, ⟨0, (1/2)⟩, strip286From16.certified 0 (by decide +kernel)⟩

def strip286Box0 : CountCover :=
  ⟨⟨⟨(143/420), (41/120)⟩, ⟨(-76307/50000), (-9503/12500)⟩, (12681/100000), (92027/100000), (19549/50000), (30213/50000), (12681/100000), (2541/25000), (695984180551/600000000000), ⟨(4738693429/10000000000), (1206379347/2500000000)⟩, ⟨(-92055188831529/125000000000000), (-45031803655787/125000000000000)⟩⟩,
   [⟨⟨(143/420), (41/120)⟩, [strip286Cell0, strip286Cell1]⟩]⟩

theorem strip286Box0_checked : strip286Box0.check 16 = true := by decide +kernel

def strip286Box1 : CountCover :=
  ⟨⟨⟨(143/420), (41/120)⟩, ⟨(-3041/4000), (36937/100000)⟩, (15679/100000), (90141/100000), (20537/50000), (62719/100000), (15679/100000), (12479/100000), (695984180551/600000000000), ⟨(4738693429/10000000000), (75701461/156250000)⟩, ⟨(-230208142901/625000000000), (2796184864957/15625000000000)⟩⟩,
   [⟨⟨(143/420), (229/672)⟩, [strip286Cell2, strip286Cell4, strip286Cell6, strip286Cell12, strip286Cell13, strip286Cell14]⟩,
    ⟨⟨(229/672), (191/560)⟩, [strip286Cell2, strip286Cell5, strip286Cell7, strip286Cell12, strip286Cell13, strip286Cell14]⟩,
    ⟨⟨(191/560), (1147/3360)⟩, [strip286Cell3, strip286Cell8, strip286Cell10, strip286Cell12, strip286Cell13, strip286Cell14]⟩,
    ⟨⟨(1147/3360), (41/120)⟩, [strip286Cell3, strip286Cell9, strip286Cell11, strip286Cell12, strip286Cell13, strip286Cell14]⟩]⟩

theorem strip286Box1_checked : strip286Box1.check 16 = true := by decide +kernel

def strip286Box2 : CountCover :=
  ⟨⟨⟨(143/420), (41/120)⟩, ⟨(4617/12500), (111287/100000)⟩, (4723/50000), (3759/4000), (35639/100000), (28501/50000), (4723/50000), (7673/100000), (695984180551/600000000000), ⟨(4738693429/10000000000), (4804521887/10000000000)⟩, ⟨(21878547561693/125000000000000), (534680827238569/1000000000000000)⟩⟩,
   [⟨⟨(143/420), (5465319172761431/16000000000000000)⟩, [strip286Cell15]⟩,
    ⟨⟨(5465319172761431/16000000000000000), (41/120)⟩, [strip286Cell15, strip286Cell16]⟩]⟩

theorem strip286Box2_checked : strip286Box2.check 16 = true := by decide +kernel

def strip286Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip286Box0, strip286Box0_checked⟩,
   ⟨strip286Box1, strip286Box1_checked⟩,
   ⟨strip286Box2, strip286Box2_checked⟩]

end Sharp.Step16.CountPlacement
