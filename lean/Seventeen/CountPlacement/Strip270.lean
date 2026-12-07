module

public import Seventeen.Cover.Strip270

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip270Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(9/28), (271/840)⟩, ⟨(-1/2), 0⟩, strip270From0.certified 0 (by decide +kernel)⟩

def strip270Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(9/28), (271/840)⟩, ⟨0, (1/4)⟩, strip270From0.certified 1 (by decide +kernel)⟩

def strip270Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(9/28), (5484315612374199/17000000000000000)⟩, ⟨0, (1/8)⟩, strip270From0.certified 2 (by decide +kernel)⟩

def strip270Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(9/28), (541/1680)⟩, ⟨(1/8), (5/32)⟩, strip270From0.certified 3 (by decide +kernel)⟩

def strip270Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(9/28), (1081/3360)⟩, ⟨(-27/32), (-13/16)⟩, strip270From0.certified 4 (by decide +kernel)⟩

def strip270Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(1081/3360), (541/1680)⟩, ⟨(-27/32), (-13/16)⟩, strip270From0.certified 5 (by decide +kernel)⟩

def strip270Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(541/1680), (271/840)⟩, ⟨(1/8), (5/32)⟩, strip270From0.certified 6 (by decide +kernel)⟩

def strip270Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(541/1680), (361/1120)⟩, ⟨(-27/32), (-13/16)⟩, strip270From0.certified 7 (by decide +kernel)⟩

def strip270Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(361/1120), (271/840)⟩, ⟨(-27/32), (-13/16)⟩, strip270From0.certified 8 (by decide +kernel)⟩

def strip270Cell9 : CountRectangle :=
  ⟨9, 6, ⟨(9/28), (271/840)⟩, ⟨(-13/16), (-3/4)⟩, strip270From0.certified 9 (by decide +kernel)⟩

def strip270Cell10 : CountRectangle :=
  ⟨10, 6, ⟨(9/28), (271/840)⟩, ⟨(-3/4), (-1/2)⟩, strip270From0.certified 10 (by decide +kernel)⟩

def strip270Cell11 : CountRectangle :=
  ⟨11, 6, ⟨(9/28), (271/840)⟩, ⟨(-1/2), 0⟩, strip270From0.certified 11 (by decide +kernel)⟩

def strip270Cell12 : CountRectangle :=
  ⟨12, 6, ⟨(9/28), (271/840)⟩, ⟨(-1/2), 0⟩, strip270From0.certified 12 (by decide +kernel)⟩

def strip270Cell13 : CountRectangle :=
  ⟨13, 6, ⟨(9/28), (271/840)⟩, ⟨0, (1/2)⟩, strip270From0.certified 13 (by decide +kernel)⟩

def strip270Box0 : CountCover :=
  ⟨⟨⟨(9/28), (271/840)⟩, ⟨(-19299/12500), (-18817/25000)⟩, (12911/100000), (92613/100000), (39079/100000), (62311/100000), (12911/100000), (301/3125), (2023022176727/1680000000000), ⟨(1167562217/2500000000), (4755320217/10000000000)⟩, ⟨(-91772924867883/125000000000000), (-21970018237289/62500000000000)⟩⟩,
   [⟨⟨(9/28), (271/840)⟩, [strip270Cell0, strip270Cell1]⟩]⟩

theorem strip270Box0_checked : strip270Box0.check 17 = true := by decide +kernel

def strip270Box1 : CountCover :=
  ⟨⟨⟨(9/28), (271/840)⟩, ⟨(-75269/100000), (35709/100000)⟩, (15897/100000), (90919/100000), (20549/50000), (3209/5000), (15897/100000), (2943/25000), (2023022176727/1680000000000), ⟨(1167562217/2500000000), (4773752971/10000000000)⟩, ⟨(-359315612374199/1000000000000000), (170465944841439/1000000000000000)⟩⟩,
   [⟨⟨(9/28), (1081/3360)⟩, [strip270Cell2, strip270Cell3, strip270Cell4, strip270Cell9, strip270Cell10, strip270Cell11]⟩,
    ⟨⟨(1081/3360), (541/1680)⟩, [strip270Cell2, strip270Cell3, strip270Cell5, strip270Cell9, strip270Cell10, strip270Cell11]⟩,
    ⟨⟨(541/1680), (361/1120)⟩, [strip270Cell2, strip270Cell6, strip270Cell7, strip270Cell9, strip270Cell10, strip270Cell11]⟩,
    ⟨⟨(361/1120), (5484315612374199/17000000000000000)⟩, [strip270Cell2, strip270Cell6, strip270Cell8, strip270Cell9, strip270Cell10, strip270Cell11]⟩,
    ⟨⟨(5484315612374199/17000000000000000), (271/840)⟩, [strip270Cell6, strip270Cell8, strip270Cell9, strip270Cell10, strip270Cell11]⟩]⟩

theorem strip270Box1_checked : strip270Box1.check 17 = true := by decide +kernel

def strip270Box2 : CountCover :=
  ⟨⟨⟨(9/28), (271/840)⟩, ⟨(8927/25000), (123993/100000)⟩, (5823/50000), (11681/12500), (38917/100000), (61971/100000), (5823/50000), (8687/100000), (2023022176727/1680000000000), ⟨(1167562217/2500000000), (1186872429/2500000000)⟩, ⟨(10422827911159/62500000000000), (147163873088997/250000000000000)⟩⟩,
   [⟨⟨(9/28), (271/840)⟩, [strip270Cell12, strip270Cell13]⟩]⟩

theorem strip270Box2_checked : strip270Box2.check 17 = true := by decide +kernel

def strip270Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip270Box0, strip270Box0_checked⟩,
   ⟨strip270Box1, strip270Box1_checked⟩,
   ⟨strip270Box2, strip270Box2_checked⟩]

end Sharp.Seventeen.CountPlacement
