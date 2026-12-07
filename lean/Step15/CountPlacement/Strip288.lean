module

public import Step15.Cover.Strip288

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip288Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(12/35), (289/840)⟩, ⟨(1/4), (1/2)⟩, strip288From0.certified 0 (by decide +kernel)⟩

def strip288Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(12/35), (289/840)⟩, ⟨(-1/2), 0⟩, strip288From0.certified 1 (by decide +kernel)⟩

def strip288Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(12/35), (289/840)⟩, ⟨(-1/2), 0⟩, strip288From0.certified 2 (by decide +kernel)⟩

def strip288Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(12/35), (289/840)⟩, ⟨0, (1/8)⟩, strip288From0.certified 3 (by decide +kernel)⟩

def strip288Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(12/35), (577/1680)⟩, ⟨(1/8), (5/32)⟩, strip288From0.certified 4 (by decide +kernel)⟩

def strip288Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(12/35), (577/1680)⟩, ⟨(5/32), (3/16)⟩, strip288From0.certified 5 (by decide +kernel)⟩

def strip288Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(577/1680), (289/840)⟩, ⟨(1/8), (5/32)⟩, strip288From0.certified 6 (by decide +kernel)⟩

def strip288Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(577/1680), (289/840)⟩, ⟨(5/32), (3/16)⟩, strip288From0.certified 7 (by decide +kernel)⟩

def strip288Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(12/35), (289/840)⟩, ⟨(-13/16), (-3/4)⟩, strip288From0.certified 8 (by decide +kernel)⟩

def strip288Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(12/35), (289/840)⟩, ⟨(1/4), (1/2)⟩, strip288From0.certified 9 (by decide +kernel)⟩

def strip288Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(12/35), (289/840)⟩, ⟨(-1/2), 0⟩, strip288From0.certified 10 (by decide +kernel)⟩

def strip288Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(12/35), (289/840)⟩, ⟨0, (1/16)⟩, strip288From0.certified 11 (by decide +kernel)⟩

def strip288Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(12/35), (577/1680)⟩, ⟨(1/16), (3/32)⟩, strip288From0.certified 12 (by decide +kernel)⟩

def strip288Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(12/35), (1153/3360)⟩, ⟨(3/32), (1/8)⟩, strip288From0.certified 13 (by decide +kernel)⟩

def strip288Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(1153/3360), (577/1680)⟩, ⟨(3/32), (1/8)⟩, strip288From0.certified 14 (by decide +kernel)⟩

def strip288Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(577/1680), (289/840)⟩, ⟨(1/16), (3/32)⟩, strip288From0.certified 15 (by decide +kernel)⟩

def strip288Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(577/1680), (11/32)⟩, ⟨(3/32), (1/8)⟩, strip288From16.certified 0 (by decide +kernel)⟩

def strip288Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(11/32), (289/840)⟩, ⟨(3/32), (1/8)⟩, strip288From16.certified 1 (by decide +kernel)⟩

def strip288Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(12/35), (461/1344)⟩, ⟨(1/8), (9/64)⟩, strip288From16.certified 2 (by decide +kernel)⟩

def strip288Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(461/1344), (1153/3360)⟩, ⟨(1/8), (9/64)⟩, strip288From16.certified 3 (by decide +kernel)⟩

def strip288Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(12/35), (461/1344)⟩, ⟨(9/64), (5/32)⟩, strip288From16.certified 4 (by decide +kernel)⟩

def strip288Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(461/1344), (1153/3360)⟩, ⟨(9/64), (5/32)⟩, strip288From16.certified 5 (by decide +kernel)⟩

def strip288Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(1153/3360), (769/2240)⟩, ⟨(1/8), (9/64)⟩, strip288From16.certified 6 (by decide +kernel)⟩

def strip288Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(769/2240), (577/1680)⟩, ⟨(1/8), (9/64)⟩, strip288From16.certified 7 (by decide +kernel)⟩

def strip288Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(1153/3360), (769/2240)⟩, ⟨(9/64), (5/32)⟩, strip288From16.certified 8 (by decide +kernel)⟩

def strip288Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(769/2240), (577/1680)⟩, ⟨(9/64), (5/32)⟩, strip288From16.certified 9 (by decide +kernel)⟩

def strip288Cell26 : CountRectangle :=
  ⟨26, 6, ⟨(12/35), (577/1680)⟩, ⟨(-27/32), (-13/16)⟩, strip288From16.certified 10 (by decide +kernel)⟩

def strip288Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(577/1680), (2309/6720)⟩, ⟨(1/8), (9/64)⟩, strip288From16.certified 11 (by decide +kernel)⟩

def strip288Cell28 : CountRectangle :=
  ⟨28, 5, ⟨(2309/6720), (11/32)⟩, ⟨(1/8), (9/64)⟩, strip288From16.certified 12 (by decide +kernel)⟩

def strip288Cell29 : CountRectangle :=
  ⟨29, 5, ⟨(577/1680), (2309/6720)⟩, ⟨(9/64), (5/32)⟩, strip288From16.certified 13 (by decide +kernel)⟩

def strip288Cell30 : CountRectangle :=
  ⟨30, 5, ⟨(2309/6720), (11/32)⟩, ⟨(9/64), (5/32)⟩, strip288From16.certified 14 (by decide +kernel)⟩

def strip288Cell31 : CountRectangle :=
  ⟨31, 5, ⟨(11/32), (2311/6720)⟩, ⟨(1/8), (9/64)⟩, strip288From16.certified 15 (by decide +kernel)⟩

def strip288Cell32 : CountRectangle :=
  ⟨32, 5, ⟨(2311/6720), (289/840)⟩, ⟨(1/8), (9/64)⟩, strip288From32.certified 0 (by decide +kernel)⟩

def strip288Cell33 : CountRectangle :=
  ⟨33, 5, ⟨(11/32), (4621/13440)⟩, ⟨(9/64), (5/32)⟩, strip288From32.certified 1 (by decide +kernel)⟩

def strip288Cell34 : CountRectangle :=
  ⟨34, 5, ⟨(4621/13440), (2311/6720)⟩, ⟨(9/64), (5/32)⟩, strip288From32.certified 2 (by decide +kernel)⟩

def strip288Cell35 : CountRectangle :=
  ⟨35, 5, ⟨(2311/6720), (1541/4480)⟩, ⟨(9/64), (5/32)⟩, strip288From32.certified 3 (by decide +kernel)⟩

def strip288Cell36 : CountRectangle :=
  ⟨36, 5, ⟨(1541/4480), (289/840)⟩, ⟨(9/64), (5/32)⟩, strip288From32.certified 4 (by decide +kernel)⟩

def strip288Cell37 : CountRectangle :=
  ⟨37, 6, ⟨(577/1680), (289/840)⟩, ⟨(-27/32), (-13/16)⟩, strip288From32.certified 5 (by decide +kernel)⟩

def strip288Cell38 : CountRectangle :=
  ⟨38, 6, ⟨(12/35), (289/840)⟩, ⟨(-13/16), (-3/4)⟩, strip288From32.certified 6 (by decide +kernel)⟩

def strip288Cell39 : CountRectangle :=
  ⟨39, 6, ⟨(12/35), (289/840)⟩, ⟨(-3/4), (-1/2)⟩, strip288From32.certified 7 (by decide +kernel)⟩

def strip288Cell40 : CountRectangle :=
  ⟨40, 5, ⟨(12/35), (289/840)⟩, ⟨0, (1/2)⟩, strip288From32.certified 8 (by decide +kernel)⟩

def strip288Cell41 : CountRectangle :=
  ⟨41, 6, ⟨(12/35), (289/840)⟩, ⟨(-1/2), 0⟩, strip288From32.certified 9 (by decide +kernel)⟩

def strip288Box0 : CountCover :=
  ⟨⟨⟨(12/35), (289/840)⟩, ⟨(-155241/100000), (-7727/10000)⟩, (14601/100000), (11277/12500), (41959/100000), (63481/100000), (14601/100000), (11727/100000), (388045921607/336000000000), ⟨(4746642207/10000000000), (2425968131/5000000000)⟩, ⟨(-376609718624571/500000000000000), (-36677304333489/100000000000000)⟩⟩,
   [⟨⟨(12/35), (289/840)⟩, [strip288Cell0, strip288Cell1]⟩]⟩

theorem strip288Box0_checked : strip288Box0.check 15 = true := by decide +kernel

def strip288Box1 : CountCover :=
  ⟨⟨⟨(12/35), (289/840)⟩, ⟨(-77271/100000), (20041/50000)⟩, (15531/100000), (44757/50000), (42439/100000), (6429/10000), (15531/100000), (12947/100000), (388045921607/336000000000), ⟨(4746642207/10000000000), (4858321263/10000000000)⟩, ⟨(-375407342313273/1000000000000000), (97365616431783/500000000000000)⟩⟩,
   [⟨⟨(12/35), (577/1680)⟩, [strip288Cell2, strip288Cell3, strip288Cell4, strip288Cell5, strip288Cell8, strip288Cell9]⟩,
    ⟨⟨(577/1680), (289/840)⟩, [strip288Cell2, strip288Cell3, strip288Cell6, strip288Cell7, strip288Cell8, strip288Cell9]⟩]⟩

theorem strip288Box1_checked : strip288Box1.check 15 = true := by decide +kernel

def strip288Box2 : CountCover :=
  ⟨⟨⟨(12/35), (289/840)⟩, ⟨(-77271/100000), (20041/50000)⟩, (2109/12500), (88699/100000), (43343/100000), (65069/100000), (2109/12500), (1347/10000), (388045921607/336000000000), ⟨(4746642207/10000000000), (1216878319/2500000000)⟩, ⟨(-94029404587449/250000000000000), (24387458391079/125000000000000)⟩⟩,
   [⟨⟨(12/35), (461/1344)⟩, [strip288Cell10, strip288Cell11, strip288Cell12, strip288Cell13, strip288Cell18, strip288Cell20, strip288Cell26, strip288Cell38, strip288Cell39]⟩,
    ⟨⟨(461/1344), (1153/3360)⟩, [strip288Cell10, strip288Cell11, strip288Cell12, strip288Cell13, strip288Cell19, strip288Cell21, strip288Cell26, strip288Cell38, strip288Cell39]⟩,
    ⟨⟨(1153/3360), (769/2240)⟩, [strip288Cell10, strip288Cell11, strip288Cell12, strip288Cell14, strip288Cell22, strip288Cell24, strip288Cell26, strip288Cell38, strip288Cell39]⟩,
    ⟨⟨(769/2240), (577/1680)⟩, [strip288Cell10, strip288Cell11, strip288Cell12, strip288Cell14, strip288Cell23, strip288Cell25, strip288Cell26, strip288Cell38, strip288Cell39]⟩,
    ⟨⟨(577/1680), (2309/6720)⟩, [strip288Cell10, strip288Cell11, strip288Cell15, strip288Cell16, strip288Cell27, strip288Cell29, strip288Cell37, strip288Cell38, strip288Cell39]⟩,
    ⟨⟨(2309/6720), (11/32)⟩, [strip288Cell10, strip288Cell11, strip288Cell15, strip288Cell16, strip288Cell28, strip288Cell30, strip288Cell37, strip288Cell38, strip288Cell39]⟩,
    ⟨⟨(11/32), (4621/13440)⟩, [strip288Cell10, strip288Cell11, strip288Cell15, strip288Cell17, strip288Cell31, strip288Cell33, strip288Cell37, strip288Cell38, strip288Cell39]⟩,
    ⟨⟨(4621/13440), (2311/6720)⟩, [strip288Cell10, strip288Cell11, strip288Cell15, strip288Cell17, strip288Cell31, strip288Cell34, strip288Cell37, strip288Cell38, strip288Cell39]⟩,
    ⟨⟨(2311/6720), (1541/4480)⟩, [strip288Cell10, strip288Cell11, strip288Cell15, strip288Cell17, strip288Cell32, strip288Cell35, strip288Cell37, strip288Cell38, strip288Cell39]⟩,
    ⟨⟨(1541/4480), (289/840)⟩, [strip288Cell10, strip288Cell11, strip288Cell15, strip288Cell17, strip288Cell32, strip288Cell36, strip288Cell37, strip288Cell38, strip288Cell39]⟩]⟩

theorem strip288Box2_checked : strip288Box2.check 15 = true := by decide +kernel

def strip288Box3 : CountCover :=
  ⟨⟨⟨(12/35), (289/840)⟩, ⟨(40081/100000), (115701/100000)⟩, (2587/25000), (18599/20000), (3743/10000), (29317/50000), (2587/25000), (421/5000), (388045921607/336000000000), ⟨(4746642207/10000000000), (192905167/400000000)⟩, ⟨(190250166298767/1000000000000000), (22319320727067/40000000000000)⟩⟩,
   [⟨⟨(12/35), (289/840)⟩, [strip288Cell40, strip288Cell41]⟩]⟩

theorem strip288Box3_checked : strip288Box3.check 15 = true := by decide +kernel

def strip288Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip288Box0, strip288Box0_checked⟩,
   ⟨strip288Box1, strip288Box1_checked⟩,
   ⟨strip288Box2, strip288Box2_checked⟩,
   ⟨strip288Box3, strip288Box3_checked⟩]

end Sharp.Step15.CountPlacement
