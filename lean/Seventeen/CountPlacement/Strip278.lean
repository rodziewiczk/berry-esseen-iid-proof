module

public import Seventeen.Cover.Strip278

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip278Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(139/420), (93/280)⟩, ⟨(-1/2), 0⟩, strip278From0.certified 0 (by decide +kernel)⟩

def strip278Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(139/420), (93/280)⟩, ⟨0, (1/16)⟩, strip278From0.certified 1 (by decide +kernel)⟩

def strip278Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(139/420), (557/1680)⟩, ⟨(1/16), (1/8)⟩, strip278From0.certified 2 (by decide +kernel)⟩

def strip278Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(557/1680), (93/280)⟩, ⟨(1/16), (1/8)⟩, strip278From0.certified 3 (by decide +kernel)⟩

def strip278Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(139/420), (53/160)⟩, ⟨(1/8), (9/64)⟩, strip278From0.certified 4 (by decide +kernel)⟩

def strip278Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(139/420), (445/1344)⟩, ⟨(9/64), (5/32)⟩, strip278From0.certified 5 (by decide +kernel)⟩

def strip278Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(445/1344), (53/160)⟩, ⟨(9/64), (5/32)⟩, strip278From0.certified 6 (by decide +kernel)⟩

def strip278Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(53/160), (557/1680)⟩, ⟨(1/8), (9/64)⟩, strip278From0.certified 7 (by decide +kernel)⟩

def strip278Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(53/160), (2227/6720)⟩, ⟨(9/64), (5/32)⟩, strip278From0.certified 8 (by decide +kernel)⟩

def strip278Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(2227/6720), (557/1680)⟩, ⟨(9/64), (5/32)⟩, strip278From0.certified 9 (by decide +kernel)⟩

def strip278Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(139/420), (445/1344)⟩, ⟨(5/32), (11/64)⟩, strip278From0.certified 10 (by decide +kernel)⟩

def strip278Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(445/1344), (53/160)⟩, ⟨(5/32), (11/64)⟩, strip278From0.certified 11 (by decide +kernel)⟩

def strip278Cell12 : CountRectangle :=
  ⟨12, 6, ⟨(139/420), (53/160)⟩, ⟨(-53/64), (-13/16)⟩, strip278From0.certified 12 (by decide +kernel)⟩

def strip278Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(53/160), (2227/6720)⟩, ⟨(5/32), (11/64)⟩, strip278From0.certified 13 (by decide +kernel)⟩

def strip278Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(2227/6720), (557/1680)⟩, ⟨(5/32), (11/64)⟩, strip278From0.certified 14 (by decide +kernel)⟩

def strip278Cell15 : CountRectangle :=
  ⟨15, 6, ⟨(53/160), (557/1680)⟩, ⟨(-53/64), (-13/16)⟩, strip278From0.certified 15 (by decide +kernel)⟩

def strip278Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(557/1680), (223/672)⟩, ⟨(1/8), (9/64)⟩, strip278From16.certified 0 (by decide +kernel)⟩

def strip278Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(557/1680), (743/2240)⟩, ⟨(9/64), (5/32)⟩, strip278From16.certified 1 (by decide +kernel)⟩

def strip278Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(743/2240), (223/672)⟩, ⟨(9/64), (5/32)⟩, strip278From16.certified 2 (by decide +kernel)⟩

def strip278Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(223/672), (93/280)⟩, ⟨(1/8), (9/64)⟩, strip278From16.certified 3 (by decide +kernel)⟩

def strip278Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(223/672), (2231/6720)⟩, ⟨(9/64), (5/32)⟩, strip278From16.certified 4 (by decide +kernel)⟩

def strip278Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(2231/6720), (93/280)⟩, ⟨(9/64), (5/32)⟩, strip278From16.certified 5 (by decide +kernel)⟩

def strip278Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(557/1680), (743/2240)⟩, ⟨(5/32), (11/64)⟩, strip278From16.certified 6 (by decide +kernel)⟩

def strip278Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(743/2240), (223/672)⟩, ⟨(5/32), (11/64)⟩, strip278From16.certified 7 (by decide +kernel)⟩

def strip278Cell24 : CountRectangle :=
  ⟨24, 6, ⟨(557/1680), (223/672)⟩, ⟨(-53/64), (-13/16)⟩, strip278From16.certified 8 (by decide +kernel)⟩

def strip278Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(223/672), (2231/6720)⟩, ⟨(5/32), (11/64)⟩, strip278From16.certified 9 (by decide +kernel)⟩

def strip278Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(2231/6720), (93/280)⟩, ⟨(5/32), (11/64)⟩, strip278From16.certified 10 (by decide +kernel)⟩

def strip278Cell27 : CountRectangle :=
  ⟨27, 6, ⟨(223/672), (93/280)⟩, ⟨(-53/64), (-13/16)⟩, strip278From16.certified 11 (by decide +kernel)⟩

def strip278Cell28 : CountRectangle :=
  ⟨28, 6, ⟨(139/420), (557/1680)⟩, ⟨(-13/16), (-3/4)⟩, strip278From16.certified 12 (by decide +kernel)⟩

def strip278Cell29 : CountRectangle :=
  ⟨29, 6, ⟨(557/1680), (93/280)⟩, ⟨(-13/16), (-3/4)⟩, strip278From16.certified 13 (by decide +kernel)⟩

def strip278Cell30 : CountRectangle :=
  ⟨30, 6, ⟨(139/420), (93/280)⟩, ⟨(-3/4), (-1/2)⟩, strip278From16.certified 14 (by decide +kernel)⟩

def strip278Cell31 : CountRectangle :=
  ⟨31, 6, ⟨(139/420), (93/280)⟩, ⟨(-3/4), (-1/2)⟩, strip278From16.certified 15 (by decide +kernel)⟩

def strip278Cell32 : CountRectangle :=
  ⟨32, 6, ⟨(139/420), (93/280)⟩, ⟨(-1/2), 0⟩, strip278From32.certified 0 (by decide +kernel)⟩

def strip278Cell33 : CountRectangle :=
  ⟨33, 6, ⟨(139/420), (93/280)⟩, ⟨(-1/2), 0⟩, strip278From32.certified 1 (by decide +kernel)⟩

def strip278Cell34 : CountRectangle :=
  ⟨34, 6, ⟨(139/420), (93/280)⟩, ⟨0, (1/2)⟩, strip278From32.certified 2 (by decide +kernel)⟩

def strip278Box0 : CountCover :=
  ⟨⟨⟨(139/420), (93/280)⟩, ⟨(-88491/50000), (-18711/25000)⟩, (16189/100000), (22671/25000), (21171/50000), (3233/5000), (16189/100000), (2483/20000), (3307527551989/2800000000000), ⟨(294097469/625000000), (961970729/2000000000)⟩, ⟨(-85125751779939/100000000000000), (-5502857742459/15625000000000)⟩⟩,
   [⟨⟨(139/420), (445/1344)⟩, [strip278Cell0, strip278Cell1, strip278Cell2, strip278Cell4, strip278Cell5, strip278Cell10, strip278Cell12, strip278Cell28, strip278Cell30]⟩,
    ⟨⟨(445/1344), (53/160)⟩, [strip278Cell0, strip278Cell1, strip278Cell2, strip278Cell4, strip278Cell6, strip278Cell11, strip278Cell12, strip278Cell28, strip278Cell30]⟩,
    ⟨⟨(53/160), (2227/6720)⟩, [strip278Cell0, strip278Cell1, strip278Cell2, strip278Cell7, strip278Cell8, strip278Cell13, strip278Cell15, strip278Cell28, strip278Cell30]⟩,
    ⟨⟨(2227/6720), (557/1680)⟩, [strip278Cell0, strip278Cell1, strip278Cell2, strip278Cell7, strip278Cell9, strip278Cell14, strip278Cell15, strip278Cell28, strip278Cell30]⟩,
    ⟨⟨(557/1680), (743/2240)⟩, [strip278Cell0, strip278Cell1, strip278Cell3, strip278Cell16, strip278Cell17, strip278Cell22, strip278Cell24, strip278Cell29, strip278Cell30]⟩,
    ⟨⟨(743/2240), (223/672)⟩, [strip278Cell0, strip278Cell1, strip278Cell3, strip278Cell16, strip278Cell18, strip278Cell23, strip278Cell24, strip278Cell29, strip278Cell30]⟩,
    ⟨⟨(223/672), (2231/6720)⟩, [strip278Cell0, strip278Cell1, strip278Cell3, strip278Cell19, strip278Cell20, strip278Cell25, strip278Cell27, strip278Cell29, strip278Cell30]⟩,
    ⟨⟨(2231/6720), (93/280)⟩, [strip278Cell0, strip278Cell1, strip278Cell3, strip278Cell19, strip278Cell21, strip278Cell26, strip278Cell27, strip278Cell29, strip278Cell30]⟩]⟩

theorem strip278Box0_checked : strip278Box0.check 17 = true := by decide +kernel

def strip278Box1 : CountCover :=
  ⟨⟨⟨(139/420), (93/280)⟩, ⟨(-14969/20000), (4499/12500)⟩, (8767/50000), (22459/25000), (169/400), (12907/20000), (8767/50000), (6707/50000), (3307527551989/2800000000000), ⟨(294097469/625000000), (4818071163/10000000000)⟩, ⟨(-72121707238947/200000000000000), (21676502162337/125000000000000)⟩⟩,
   [⟨⟨(139/420), (93/280)⟩, [strip278Cell31, strip278Cell32]⟩]⟩

theorem strip278Box1_checked : strip278Box1.check 17 = true := by decide +kernel

def strip278Box2 : CountCover :=
  ⟨⟨⟨(139/420), (93/280)⟩, ⟨(35991/100000), (7329/6250)⟩, (10377/100000), (47007/50000), (36983/100000), (14813/25000), (10377/100000), (807/10000), (3307527551989/2800000000000), ⟨(294097469/625000000), (4774181577/10000000000)⟩, ⟨(10584862006779/62500000000000), (34989976777833/62500000000000)⟩⟩,
   [⟨⟨(139/420), (93/280)⟩, [strip278Cell33, strip278Cell34]⟩]⟩

theorem strip278Box2_checked : strip278Box2.check 17 = true := by decide +kernel

def strip278Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip278Box0, strip278Box0_checked⟩,
   ⟨strip278Box1, strip278Box1_checked⟩,
   ⟨strip278Box2, strip278Box2_checked⟩]

end Sharp.Seventeen.CountPlacement
