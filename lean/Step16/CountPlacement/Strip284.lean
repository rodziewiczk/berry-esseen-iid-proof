module

public import Step16.Cover.Strip284

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip284Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(71/210), (19/56)⟩, ⟨(-1/2), 0⟩, strip284From0.certified 0 (by decide +kernel)⟩

def strip284Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(71/210), (19/56)⟩, ⟨0, (1/4)⟩, strip284From0.certified 1 (by decide +kernel)⟩

def strip284Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(71/210), (19/56)⟩, ⟨0, (1/16)⟩, strip284From0.certified 2 (by decide +kernel)⟩

def strip284Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(71/210), (569/1680)⟩, ⟨(1/16), (1/8)⟩, strip284From0.certified 3 (by decide +kernel)⟩

def strip284Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(569/1680), (19/56)⟩, ⟨(1/16), (1/8)⟩, strip284From0.certified 4 (by decide +kernel)⟩

def strip284Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(71/210), (379/1120)⟩, ⟨(1/8), (9/64)⟩, strip284From0.certified 5 (by decide +kernel)⟩

def strip284Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(71/210), (2273/6720)⟩, ⟨(9/64), (5/32)⟩, strip284From0.certified 6 (by decide +kernel)⟩

def strip284Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(2273/6720), (4547/13440)⟩, ⟨(9/64), (5/32)⟩, strip284From0.certified 7 (by decide +kernel)⟩

def strip284Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(4547/13440), (379/1120)⟩, ⟨(9/64), (5/32)⟩, strip284From0.certified 8 (by decide +kernel)⟩

def strip284Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(379/1120), (569/1680)⟩, ⟨(1/8), (9/64)⟩, strip284From0.certified 9 (by decide +kernel)⟩

def strip284Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(379/1120), (4549/13440)⟩, ⟨(9/64), (5/32)⟩, strip284From0.certified 10 (by decide +kernel)⟩

def strip284Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(4549/13440), (65/192)⟩, ⟨(9/64), (5/32)⟩, strip284From0.certified 11 (by decide +kernel)⟩

def strip284Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(65/192), (1517/4480)⟩, ⟨(9/64), (5/32)⟩, strip284From0.certified 12 (by decide +kernel)⟩

def strip284Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(1517/4480), (569/1680)⟩, ⟨(9/64), (5/32)⟩, strip284From0.certified 13 (by decide +kernel)⟩

def strip284Cell14 : CountRectangle :=
  ⟨14, 6, ⟨(71/210), (379/1120)⟩, ⟨(-27/32), (-53/64)⟩, strip284From0.certified 14 (by decide +kernel)⟩

def strip284Cell15 : CountRectangle :=
  ⟨15, 6, ⟨(71/210), (379/1120)⟩, ⟨(-53/64), (-13/16)⟩, strip284From0.certified 15 (by decide +kernel)⟩

def strip284Cell16 : CountRectangle :=
  ⟨16, 6, ⟨(379/1120), (569/1680)⟩, ⟨(-27/32), (-53/64)⟩, strip284From16.certified 0 (by decide +kernel)⟩

def strip284Cell17 : CountRectangle :=
  ⟨17, 6, ⟨(379/1120), (569/1680)⟩, ⟨(-53/64), (-13/16)⟩, strip284From16.certified 1 (by decide +kernel)⟩

def strip284Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(569/1680), (1139/3360)⟩, ⟨(1/8), (9/64)⟩, strip284From16.certified 2 (by decide +kernel)⟩

def strip284Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(569/1680), (4553/13440)⟩, ⟨(9/64), (5/32)⟩, strip284From16.certified 3 (by decide +kernel)⟩

def strip284Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(4553/13440), (759/2240)⟩, ⟨(9/64), (5/32)⟩, strip284From16.certified 4 (by decide +kernel)⟩

def strip284Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(759/2240), (911/2688)⟩, ⟨(9/64), (5/32)⟩, strip284From16.certified 5 (by decide +kernel)⟩

def strip284Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(911/2688), (1139/3360)⟩, ⟨(9/64), (5/32)⟩, strip284From16.certified 6 (by decide +kernel)⟩

def strip284Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(1139/3360), (19/56)⟩, ⟨(1/8), (9/64)⟩, strip284From16.certified 7 (by decide +kernel)⟩

def strip284Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(1139/3360), (217/640)⟩, ⟨(9/64), (5/32)⟩, strip284From16.certified 8 (by decide +kernel)⟩

def strip284Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(217/640), (2279/6720)⟩, ⟨(9/64), (5/32)⟩, strip284From16.certified 9 (by decide +kernel)⟩

def strip284Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(2279/6720), (4559/13440)⟩, ⟨(9/64), (5/32)⟩, strip284From16.certified 10 (by decide +kernel)⟩

def strip284Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(4559/13440), (19/56)⟩, ⟨(9/64), (5/32)⟩, strip284From16.certified 11 (by decide +kernel)⟩

def strip284Cell28 : CountRectangle :=
  ⟨28, 6, ⟨(569/1680), (759/2240)⟩, ⟨(-27/32), (-53/64)⟩, strip284From16.certified 12 (by decide +kernel)⟩

def strip284Cell29 : CountRectangle :=
  ⟨29, 6, ⟨(759/2240), (1139/3360)⟩, ⟨(-27/32), (-53/64)⟩, strip284From16.certified 13 (by decide +kernel)⟩

def strip284Cell30 : CountRectangle :=
  ⟨30, 6, ⟨(569/1680), (1139/3360)⟩, ⟨(-53/64), (-13/16)⟩, strip284From16.certified 14 (by decide +kernel)⟩

def strip284Cell31 : CountRectangle :=
  ⟨31, 6, ⟨(1139/3360), (2279/6720)⟩, ⟨(-27/32), (-53/64)⟩, strip284From16.certified 15 (by decide +kernel)⟩

def strip284Cell32 : CountRectangle :=
  ⟨32, 6, ⟨(2279/6720), (19/56)⟩, ⟨(-27/32), (-53/64)⟩, strip284From32.certified 0 (by decide +kernel)⟩

def strip284Cell33 : CountRectangle :=
  ⟨33, 6, ⟨(1139/3360), (19/56)⟩, ⟨(-53/64), (-13/16)⟩, strip284From32.certified 1 (by decide +kernel)⟩

def strip284Cell34 : CountRectangle :=
  ⟨34, 6, ⟨(71/210), (19/56)⟩, ⟨(-13/16), (-3/4)⟩, strip284From32.certified 2 (by decide +kernel)⟩

def strip284Cell35 : CountRectangle :=
  ⟨35, 6, ⟨(71/210), (19/56)⟩, ⟨(-3/4), (-1/2)⟩, strip284From32.certified 3 (by decide +kernel)⟩

def strip284Cell36 : CountRectangle :=
  ⟨36, 6, ⟨(71/210), (19/56)⟩, ⟨(-1/2), 0⟩, strip284From32.certified 4 (by decide +kernel)⟩

def strip284Cell37 : CountRectangle :=
  ⟨37, 6, ⟨(71/210), (19/56)⟩, ⟨(-1/2), 0⟩, strip284From32.certified 5 (by decide +kernel)⟩

def strip284Box0 : CountCover :=
  ⟨⟨⟨(71/210), (19/56)⟩, ⟨(-76307/50000), (-9503/12500)⟩, (1597/12500), (18401/20000), (39261/100000), (30427/50000), (1597/12500), (5073/50000), (46605846979/40000000000), ⟨(2365305731/5000000000), (48182561/100000000)⟩, ⟨(-3676666682227/5000000000000), (-22477500361693/62500000000000)⟩⟩,
   [⟨⟨(71/210), (19/56)⟩, [strip284Cell0, strip284Cell1]⟩]⟩

theorem strip284Box0_checked : strip284Box0.check 16 = true := by decide +kernel

def strip284Box1 : CountCover :=
  ⟨⟨⟨(71/210), (19/56)⟩, ⟨(-3041/4000), (36937/100000)⟩, (15933/100000), (90031/100000), (41463/100000), (63269/100000), (15933/100000), (6283/50000), (46605846979/40000000000), ⟨(2365305731/5000000000), (4838688287/10000000000)⟩, ⟨(-14714451080767/40000000000000), (178726629256919/1000000000000000)⟩⟩,
   [⟨⟨(71/210), (2273/6720)⟩, [strip284Cell2, strip284Cell3, strip284Cell5, strip284Cell6, strip284Cell14, strip284Cell15, strip284Cell34, strip284Cell35, strip284Cell36]⟩,
    ⟨⟨(2273/6720), (4547/13440)⟩, [strip284Cell2, strip284Cell3, strip284Cell5, strip284Cell7, strip284Cell14, strip284Cell15, strip284Cell34, strip284Cell35, strip284Cell36]⟩,
    ⟨⟨(4547/13440), (379/1120)⟩, [strip284Cell2, strip284Cell3, strip284Cell5, strip284Cell8, strip284Cell14, strip284Cell15, strip284Cell34, strip284Cell35, strip284Cell36]⟩,
    ⟨⟨(379/1120), (4549/13440)⟩, [strip284Cell2, strip284Cell3, strip284Cell9, strip284Cell10, strip284Cell16, strip284Cell17, strip284Cell34, strip284Cell35, strip284Cell36]⟩,
    ⟨⟨(4549/13440), (65/192)⟩, [strip284Cell2, strip284Cell3, strip284Cell9, strip284Cell11, strip284Cell16, strip284Cell17, strip284Cell34, strip284Cell35, strip284Cell36]⟩,
    ⟨⟨(65/192), (1517/4480)⟩, [strip284Cell2, strip284Cell3, strip284Cell9, strip284Cell12, strip284Cell16, strip284Cell17, strip284Cell34, strip284Cell35, strip284Cell36]⟩,
    ⟨⟨(1517/4480), (569/1680)⟩, [strip284Cell2, strip284Cell3, strip284Cell9, strip284Cell13, strip284Cell16, strip284Cell17, strip284Cell34, strip284Cell35, strip284Cell36]⟩,
    ⟨⟨(569/1680), (4553/13440)⟩, [strip284Cell2, strip284Cell4, strip284Cell18, strip284Cell19, strip284Cell28, strip284Cell30, strip284Cell34, strip284Cell35, strip284Cell36]⟩,
    ⟨⟨(4553/13440), (759/2240)⟩, [strip284Cell2, strip284Cell4, strip284Cell18, strip284Cell20, strip284Cell28, strip284Cell30, strip284Cell34, strip284Cell35, strip284Cell36]⟩,
    ⟨⟨(759/2240), (911/2688)⟩, [strip284Cell2, strip284Cell4, strip284Cell18, strip284Cell21, strip284Cell29, strip284Cell30, strip284Cell34, strip284Cell35, strip284Cell36]⟩,
    ⟨⟨(911/2688), (1139/3360)⟩, [strip284Cell2, strip284Cell4, strip284Cell18, strip284Cell22, strip284Cell29, strip284Cell30, strip284Cell34, strip284Cell35, strip284Cell36]⟩,
    ⟨⟨(1139/3360), (217/640)⟩, [strip284Cell2, strip284Cell4, strip284Cell23, strip284Cell24, strip284Cell31, strip284Cell33, strip284Cell34, strip284Cell35, strip284Cell36]⟩,
    ⟨⟨(217/640), (2279/6720)⟩, [strip284Cell2, strip284Cell4, strip284Cell23, strip284Cell25, strip284Cell31, strip284Cell33, strip284Cell34, strip284Cell35, strip284Cell36]⟩,
    ⟨⟨(2279/6720), (4559/13440)⟩, [strip284Cell2, strip284Cell4, strip284Cell23, strip284Cell26, strip284Cell32, strip284Cell33, strip284Cell34, strip284Cell35, strip284Cell36]⟩,
    ⟨⟨(4559/13440), (19/56)⟩, [strip284Cell2, strip284Cell4, strip284Cell23, strip284Cell27, strip284Cell32, strip284Cell33, strip284Cell34, strip284Cell35, strip284Cell36]⟩]⟩

theorem strip284Box1_checked : strip284Box1.check 16 = true := by decide +kernel

def strip284Box2 : CountCover :=
  ⟨⟨⟨(71/210), (19/56)⟩, ⟨(4617/12500), (56183/50000)⟩, (9651/100000), (23469/25000), (35909/100000), (1151/2000), (9651/100000), (3881/50000), (46605846979/40000000000), ⟨(2365305731/5000000000), (191917813/400000000)⟩, ⟨(10920616560027/62500000000000), (10782518487779/20000000000000)⟩⟩,
   [⟨⟨(71/210), (19/56)⟩, [strip284Cell37]⟩]⟩

theorem strip284Box2_checked : strip284Box2.check 16 = true := by decide +kernel

def strip284Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip284Box0, strip284Box0_checked⟩,
   ⟨strip284Box1, strip284Box1_checked⟩,
   ⟨strip284Box2, strip284Box2_checked⟩]

end Sharp.Step16.CountPlacement
