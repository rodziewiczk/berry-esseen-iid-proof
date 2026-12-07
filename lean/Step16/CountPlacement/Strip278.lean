module

public import Step16.Cover.Strip278

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip278Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(139/420), (93/280)⟩, ⟨(-1/2), 0⟩, strip278From0.certified 0 (by decide +kernel)⟩

def strip278Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(139/420), (93/280)⟩, ⟨(-1/2), 0⟩, strip278From0.certified 1 (by decide +kernel)⟩

def strip278Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(139/420), (93/280)⟩, ⟨0, (1/8)⟩, strip278From0.certified 2 (by decide +kernel)⟩

def strip278Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(139/420), (557/1680)⟩, ⟨(1/8), (3/16)⟩, strip278From0.certified 3 (by decide +kernel)⟩

def strip278Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(557/1680), (93/280)⟩, ⟨(1/8), (3/16)⟩, strip278From0.certified 4 (by decide +kernel)⟩

def strip278Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(139/420), (93/280)⟩, ⟨(3/16), (1/4)⟩, strip278From0.certified 5 (by decide +kernel)⟩

def strip278Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(139/420), (93/280)⟩, ⟨(1/4), (1/2)⟩, strip278From0.certified 6 (by decide +kernel)⟩

def strip278Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(139/420), (93/280)⟩, ⟨(-1/2), 0⟩, strip278From0.certified 7 (by decide +kernel)⟩

def strip278Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(139/420), (93/280)⟩, ⟨0, (1/16)⟩, strip278From0.certified 8 (by decide +kernel)⟩

def strip278Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(139/420), (557/1680)⟩, ⟨(1/16), (1/8)⟩, strip278From0.certified 9 (by decide +kernel)⟩

def strip278Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(557/1680), (93/280)⟩, ⟨(1/16), (1/8)⟩, strip278From0.certified 10 (by decide +kernel)⟩

def strip278Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(139/420), (53/160)⟩, ⟨(1/8), (9/64)⟩, strip278From0.certified 11 (by decide +kernel)⟩

def strip278Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(139/420), (1483/4480)⟩, ⟨(9/64), (5/32)⟩, strip278From0.certified 12 (by decide +kernel)⟩

def strip278Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(1483/4480), (445/1344)⟩, ⟨(9/64), (5/32)⟩, strip278From0.certified 13 (by decide +kernel)⟩

def strip278Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(445/1344), (4451/13440)⟩, ⟨(9/64), (5/32)⟩, strip278From0.certified 14 (by decide +kernel)⟩

def strip278Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(4451/13440), (53/160)⟩, ⟨(9/64), (5/32)⟩, strip278From0.certified 15 (by decide +kernel)⟩

def strip278Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(53/160), (557/1680)⟩, ⟨(1/8), (9/64)⟩, strip278From16.certified 0 (by decide +kernel)⟩

def strip278Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(53/160), (4453/13440)⟩, ⟨(9/64), (5/32)⟩, strip278From16.certified 1 (by decide +kernel)⟩

def strip278Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(4453/13440), (2227/6720)⟩, ⟨(9/64), (5/32)⟩, strip278From16.certified 2 (by decide +kernel)⟩

def strip278Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(2227/6720), (297/896)⟩, ⟨(9/64), (5/32)⟩, strip278From16.certified 3 (by decide +kernel)⟩

def strip278Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(297/896), (557/1680)⟩, ⟨(9/64), (5/32)⟩, strip278From16.certified 4 (by decide +kernel)⟩

def strip278Cell21 : CountRectangle :=
  ⟨21, 6, ⟨(139/420), (53/160)⟩, ⟨(-27/32), (-13/16)⟩, strip278From16.certified 5 (by decide +kernel)⟩

def strip278Cell22 : CountRectangle :=
  ⟨22, 6, ⟨(53/160), (557/1680)⟩, ⟨(-27/32), (-13/16)⟩, strip278From16.certified 6 (by decide +kernel)⟩

def strip278Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(557/1680), (223/672)⟩, ⟨(1/8), (9/64)⟩, strip278From16.certified 7 (by decide +kernel)⟩

def strip278Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(557/1680), (4457/13440)⟩, ⟨(9/64), (5/32)⟩, strip278From16.certified 8 (by decide +kernel)⟩

def strip278Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(4457/13440), (743/2240)⟩, ⟨(9/64), (5/32)⟩, strip278From16.certified 9 (by decide +kernel)⟩

def strip278Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(743/2240), (637/1920)⟩, ⟨(9/64), (5/32)⟩, strip278From16.certified 10 (by decide +kernel)⟩

def strip278Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(637/1920), (223/672)⟩, ⟨(9/64), (5/32)⟩, strip278From16.certified 11 (by decide +kernel)⟩

def strip278Cell28 : CountRectangle :=
  ⟨28, 5, ⟨(223/672), (93/280)⟩, ⟨(1/8), (9/64)⟩, strip278From16.certified 12 (by decide +kernel)⟩

def strip278Cell29 : CountRectangle :=
  ⟨29, 5, ⟨(223/672), (1487/4480)⟩, ⟨(9/64), (5/32)⟩, strip278From16.certified 13 (by decide +kernel)⟩

def strip278Cell30 : CountRectangle :=
  ⟨30, 5, ⟨(1487/4480), (2231/6720)⟩, ⟨(9/64), (5/32)⟩, strip278From16.certified 14 (by decide +kernel)⟩

def strip278Cell31 : CountRectangle :=
  ⟨31, 5, ⟨(2231/6720), (4463/13440)⟩, ⟨(9/64), (5/32)⟩, strip278From16.certified 15 (by decide +kernel)⟩

def strip278Cell32 : CountRectangle :=
  ⟨32, 5, ⟨(4463/13440), (93/280)⟩, ⟨(9/64), (5/32)⟩, strip278From32.certified 0 (by decide +kernel)⟩

def strip278Cell33 : CountRectangle :=
  ⟨33, 6, ⟨(557/1680), (223/672)⟩, ⟨(-27/32), (-13/16)⟩, strip278From32.certified 1 (by decide +kernel)⟩

def strip278Cell34 : CountRectangle :=
  ⟨34, 6, ⟨(223/672), (93/280)⟩, ⟨(-27/32), (-13/16)⟩, strip278From32.certified 2 (by decide +kernel)⟩

def strip278Cell35 : CountRectangle :=
  ⟨35, 6, ⟨(139/420), (93/280)⟩, ⟨(-13/16), (-3/4)⟩, strip278From32.certified 3 (by decide +kernel)⟩

def strip278Cell36 : CountRectangle :=
  ⟨36, 6, ⟨(139/420), (93/280)⟩, ⟨(-3/4), (-1/2)⟩, strip278From32.certified 4 (by decide +kernel)⟩

def strip278Cell37 : CountRectangle :=
  ⟨37, 5, ⟨(139/420), (93/280)⟩, ⟨0, (1/2)⟩, strip278From32.certified 5 (by decide +kernel)⟩

def strip278Cell38 : CountRectangle :=
  ⟨38, 6, ⟨(139/420), (93/280)⟩, ⟨(-1/2), 0⟩, strip278From32.certified 6 (by decide +kernel)⟩

def strip278Box0 : CountCover :=
  ⟨⟨⟨(139/420), (93/280)⟩, ⟨(-1949/1250), (-19149/25000)⟩, (3473/25000), (18289/20000), (40599/100000), (1971/3125), (3473/25000), (2677/25000), (3307527551989/2800000000000), ⟨(294097469/625000000), (960221807/2000000000)⟩, ⟨(-1871472301843/2500000000000), (-5631672433881/15625000000000)⟩⟩,
   [⟨⟨(139/420), (93/280)⟩, [strip278Cell0]⟩]⟩

theorem strip278Box0_checked : strip278Box0.check 16 = true := by decide +kernel

def strip278Box1 : CountCover :=
  ⟨⟨⟨(139/420), (93/280)⟩, ⟨(-76597/100000), (9139/25000)⟩, (943/6250), (45319/50000), (41243/100000), (15959/25000), (943/6250), (11993/100000), (3307527551989/2800000000000), ⟨(294097469/625000000), (2404443697/5000000000)⟩, ⟨(-184173173859109/500000000000000), (21974210946883/125000000000000)⟩⟩,
   [⟨⟨(139/420), (557/1680)⟩, [strip278Cell1, strip278Cell2, strip278Cell3, strip278Cell5, strip278Cell6]⟩,
    ⟨⟨(557/1680), (93/280)⟩, [strip278Cell1, strip278Cell2, strip278Cell4, strip278Cell5, strip278Cell6]⟩]⟩

theorem strip278Box1_checked : strip278Box1.check 16 = true := by decide +kernel

def strip278Box2 : CountCover :=
  ⟨⟨⟨(139/420), (93/280)⟩, ⟨(-76597/100000), (9139/25000)⟩, (16417/100000), (5617/6250), (10557/25000), (32367/50000), (16417/100000), (1573/12500), (3307527551989/2800000000000), ⟨(294097469/625000000), (2408758003/5000000000)⟩, ⟨(-184503636755791/500000000000000), (22013639389417/125000000000000)⟩⟩,
   [⟨⟨(139/420), (1483/4480)⟩, [strip278Cell7, strip278Cell8, strip278Cell9, strip278Cell11, strip278Cell12, strip278Cell21, strip278Cell35, strip278Cell36]⟩,
    ⟨⟨(1483/4480), (445/1344)⟩, [strip278Cell7, strip278Cell8, strip278Cell9, strip278Cell11, strip278Cell13, strip278Cell21, strip278Cell35, strip278Cell36]⟩,
    ⟨⟨(445/1344), (4451/13440)⟩, [strip278Cell7, strip278Cell8, strip278Cell9, strip278Cell11, strip278Cell14, strip278Cell21, strip278Cell35, strip278Cell36]⟩,
    ⟨⟨(4451/13440), (53/160)⟩, [strip278Cell7, strip278Cell8, strip278Cell9, strip278Cell11, strip278Cell15, strip278Cell21, strip278Cell35, strip278Cell36]⟩,
    ⟨⟨(53/160), (4453/13440)⟩, [strip278Cell7, strip278Cell8, strip278Cell9, strip278Cell16, strip278Cell17, strip278Cell22, strip278Cell35, strip278Cell36]⟩,
    ⟨⟨(4453/13440), (2227/6720)⟩, [strip278Cell7, strip278Cell8, strip278Cell9, strip278Cell16, strip278Cell18, strip278Cell22, strip278Cell35, strip278Cell36]⟩,
    ⟨⟨(2227/6720), (297/896)⟩, [strip278Cell7, strip278Cell8, strip278Cell9, strip278Cell16, strip278Cell19, strip278Cell22, strip278Cell35, strip278Cell36]⟩,
    ⟨⟨(297/896), (557/1680)⟩, [strip278Cell7, strip278Cell8, strip278Cell9, strip278Cell16, strip278Cell20, strip278Cell22, strip278Cell35, strip278Cell36]⟩,
    ⟨⟨(557/1680), (4457/13440)⟩, [strip278Cell7, strip278Cell8, strip278Cell10, strip278Cell23, strip278Cell24, strip278Cell33, strip278Cell35, strip278Cell36]⟩,
    ⟨⟨(4457/13440), (743/2240)⟩, [strip278Cell7, strip278Cell8, strip278Cell10, strip278Cell23, strip278Cell25, strip278Cell33, strip278Cell35, strip278Cell36]⟩,
    ⟨⟨(743/2240), (637/1920)⟩, [strip278Cell7, strip278Cell8, strip278Cell10, strip278Cell23, strip278Cell26, strip278Cell33, strip278Cell35, strip278Cell36]⟩,
    ⟨⟨(637/1920), (223/672)⟩, [strip278Cell7, strip278Cell8, strip278Cell10, strip278Cell23, strip278Cell27, strip278Cell33, strip278Cell35, strip278Cell36]⟩,
    ⟨⟨(223/672), (1487/4480)⟩, [strip278Cell7, strip278Cell8, strip278Cell10, strip278Cell28, strip278Cell29, strip278Cell34, strip278Cell35, strip278Cell36]⟩,
    ⟨⟨(1487/4480), (2231/6720)⟩, [strip278Cell7, strip278Cell8, strip278Cell10, strip278Cell28, strip278Cell30, strip278Cell34, strip278Cell35, strip278Cell36]⟩,
    ⟨⟨(2231/6720), (4463/13440)⟩, [strip278Cell7, strip278Cell8, strip278Cell10, strip278Cell28, strip278Cell31, strip278Cell34, strip278Cell35, strip278Cell36]⟩,
    ⟨⟨(4463/13440), (93/280)⟩, [strip278Cell7, strip278Cell8, strip278Cell10, strip278Cell28, strip278Cell32, strip278Cell34, strip278Cell35, strip278Cell36]⟩]⟩

theorem strip278Box2_checked : strip278Box2.check 16 = true := by decide +kernel

def strip278Box3 : CountCover :=
  ⟨⟨⟨(139/420), (93/280)⟩, ⟨(7311/20000), (116127/100000)⟩, (10417/100000), (18701/20000), (18471/50000), (29673/50000), (10417/100000), (8131/100000), (3307527551989/2800000000000), ⟨(294097469/625000000), (4778437031/10000000000)⟩, ⟨(2150146595859/12500000000000), (554905557098937/1000000000000000)⟩⟩,
   [⟨⟨(139/420), (93/280)⟩, [strip278Cell37, strip278Cell38]⟩]⟩

theorem strip278Box3_checked : strip278Box3.check 16 = true := by decide +kernel

def strip278Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip278Box0, strip278Box0_checked⟩,
   ⟨strip278Box1, strip278Box1_checked⟩,
   ⟨strip278Box2, strip278Box2_checked⟩,
   ⟨strip278Box3, strip278Box3_checked⟩]

end Sharp.Step16.CountPlacement
