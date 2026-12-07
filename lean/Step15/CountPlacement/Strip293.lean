module

public import Step15.Cover.Strip293

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip293Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(293/840), (1746957691460579/5000000000000000)⟩, ⟨(1/4), (1/2)⟩, strip293From0.certified 0 (by decide +kernel)⟩

def strip293Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(293/840), (7/20)⟩, ⟨(-1/2), 0⟩, strip293From0.certified 1 (by decide +kernel)⟩

def strip293Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(293/840), (7/20)⟩, ⟨(-1/2), 0⟩, strip293From0.certified 2 (by decide +kernel)⟩

def strip293Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(293/840), (7/20)⟩, ⟨0, (1/8)⟩, strip293From0.certified 3 (by decide +kernel)⟩

def strip293Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(293/840), (587/1680)⟩, ⟨(1/8), (3/16)⟩, strip293From0.certified 4 (by decide +kernel)⟩

def strip293Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(587/1680), (7/20)⟩, ⟨(1/8), (3/16)⟩, strip293From0.certified 5 (by decide +kernel)⟩

def strip293Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(293/840), (7/20)⟩, ⟨(3/16), (1/4)⟩, strip293From0.certified 6 (by decide +kernel)⟩

def strip293Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(293/840), (7/20)⟩, ⟨(1/4), (1/2)⟩, strip293From0.certified 7 (by decide +kernel)⟩

def strip293Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(293/840), (7/20)⟩, ⟨(-1/2), 0⟩, strip293From0.certified 8 (by decide +kernel)⟩

def strip293Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(293/840), (7/20)⟩, ⟨0, (1/16)⟩, strip293From0.certified 9 (by decide +kernel)⟩

def strip293Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(293/840), (587/1680)⟩, ⟨(1/16), (1/8)⟩, strip293From0.certified 10 (by decide +kernel)⟩

def strip293Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(587/1680), (7/20)⟩, ⟨(1/16), (1/8)⟩, strip293From0.certified 11 (by decide +kernel)⟩

def strip293Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(293/840), (391/1120)⟩, ⟨(1/8), (9/64)⟩, strip293From0.certified 12 (by decide +kernel)⟩

def strip293Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(293/840), (1563/4480)⟩, ⟨(9/64), (5/32)⟩, strip293From0.certified 13 (by decide +kernel)⟩

def strip293Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(1563/4480), (67/192)⟩, ⟨(9/64), (5/32)⟩, strip293From0.certified 14 (by decide +kernel)⟩

def strip293Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(67/192), (4691/13440)⟩, ⟨(9/64), (5/32)⟩, strip293From0.certified 15 (by decide +kernel)⟩

def strip293Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(4691/13440), (391/1120)⟩, ⟨(9/64), (5/32)⟩, strip293From16.certified 0 (by decide +kernel)⟩

def strip293Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(391/1120), (587/1680)⟩, ⟨(1/8), (9/64)⟩, strip293From16.certified 1 (by decide +kernel)⟩

def strip293Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(391/1120), (4693/13440)⟩, ⟨(9/64), (5/32)⟩, strip293From16.certified 2 (by decide +kernel)⟩

def strip293Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(4693/13440), (2347/6720)⟩, ⟨(9/64), (5/32)⟩, strip293From16.certified 3 (by decide +kernel)⟩

def strip293Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(2347/6720), (313/896)⟩, ⟨(9/64), (5/32)⟩, strip293From16.certified 4 (by decide +kernel)⟩

def strip293Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(313/896), (587/1680)⟩, ⟨(9/64), (5/32)⟩, strip293From16.certified 5 (by decide +kernel)⟩

def strip293Cell22 : CountRectangle :=
  ⟨22, 6, ⟨(293/840), (587/1680)⟩, ⟨(-27/32), (-13/16)⟩, strip293From16.certified 6 (by decide +kernel)⟩

def strip293Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(587/1680), (235/672)⟩, ⟨(1/8), (9/64)⟩, strip293From16.certified 7 (by decide +kernel)⟩

def strip293Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(587/1680), (671/1920)⟩, ⟨(9/64), (5/32)⟩, strip293From16.certified 8 (by decide +kernel)⟩

def strip293Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(671/1920), (783/2240)⟩, ⟨(9/64), (5/32)⟩, strip293From16.certified 9 (by decide +kernel)⟩

def strip293Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(783/2240), (4699/13440)⟩, ⟨(9/64), (5/32)⟩, strip293From16.certified 10 (by decide +kernel)⟩

def strip293Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(4699/13440), (235/672)⟩, ⟨(9/64), (5/32)⟩, strip293From16.certified 11 (by decide +kernel)⟩

def strip293Cell28 : CountRectangle :=
  ⟨28, 5, ⟨(235/672), (7/20)⟩, ⟨(1/8), (9/64)⟩, strip293From16.certified 12 (by decide +kernel)⟩

def strip293Cell29 : CountRectangle :=
  ⟨29, 5, ⟨(235/672), (1567/4480)⟩, ⟨(9/64), (5/32)⟩, strip293From16.certified 13 (by decide +kernel)⟩

def strip293Cell30 : CountRectangle :=
  ⟨30, 5, ⟨(1567/4480), (2351/6720)⟩, ⟨(9/64), (5/32)⟩, strip293From16.certified 14 (by decide +kernel)⟩

def strip293Cell31 : CountRectangle :=
  ⟨31, 5, ⟨(2351/6720), (4703/13440)⟩, ⟨(9/64), (5/32)⟩, strip293From16.certified 15 (by decide +kernel)⟩

def strip293Cell32 : CountRectangle :=
  ⟨32, 5, ⟨(4703/13440), (7/20)⟩, ⟨(9/64), (5/32)⟩, strip293From32.certified 0 (by decide +kernel)⟩

def strip293Cell33 : CountRectangle :=
  ⟨33, 6, ⟨(587/1680), (7/20)⟩, ⟨(-27/32), (-13/16)⟩, strip293From32.certified 1 (by decide +kernel)⟩

def strip293Cell34 : CountRectangle :=
  ⟨34, 6, ⟨(293/840), (7/20)⟩, ⟨(-13/16), (-3/4)⟩, strip293From32.certified 2 (by decide +kernel)⟩

def strip293Cell35 : CountRectangle :=
  ⟨35, 6, ⟨(293/840), (7/20)⟩, ⟨(-3/4), (-1/2)⟩, strip293From32.certified 3 (by decide +kernel)⟩

def strip293Cell36 : CountRectangle :=
  ⟨36, 5, ⟨(293/840), (7/20)⟩, ⟨0, (1/2)⟩, strip293From32.certified 4 (by decide +kernel)⟩

def strip293Cell37 : CountRectangle :=
  ⟨37, 6, ⟨(293/840), (7/20)⟩, ⟨(-1/2), 0⟩, strip293From32.certified 5 (by decide +kernel)⟩

def strip293Box0 : CountCover :=
  ⟨⟨⟨(293/840), (7/20)⟩, ⟨(-152339/100000), (-7727/10000)⟩, (1691/12500), (90827/100000), (10177/25000), (61441/100000), (1691/12500), (11141/100000), (142828809/125000000), ⟨(4765935793/10000000000), (4863318483/10000000000)⟩, ⟨(-740873074381737/1000000000000000), (-36826385872511/100000000000000)⟩⟩,
   [⟨⟨(293/840), (1746957691460579/5000000000000000)⟩, [strip293Cell0, strip293Cell1]⟩,
    ⟨⟨(1746957691460579/5000000000000000), (7/20)⟩, [strip293Cell1]⟩]⟩

theorem strip293Box0_checked : strip293Box0.check 15 = true := by decide +kernel

def strip293Box1 : CountCover :=
  ⟨⟨⟨(293/840), (7/20)⟩, ⟨(-77271/100000), (20041/50000)⟩, (289/2000), (90137/100000), (41121/100000), (7783/12500), (289/2000), (12279/100000), (142828809/125000000), ⟨(4765935793/10000000000), (4869633799/10000000000)⟩, ⟨(-376281473282529/1000000000000000), (97592330965759/500000000000000)⟩⟩,
   [⟨⟨(293/840), (587/1680)⟩, [strip293Cell2, strip293Cell3, strip293Cell4, strip293Cell6, strip293Cell7]⟩,
    ⟨⟨(587/1680), (7/20)⟩, [strip293Cell2, strip293Cell3, strip293Cell5, strip293Cell6, strip293Cell7]⟩]⟩

theorem strip293Box1_checked : strip293Box1.check 15 = true := by decide +kernel

def strip293Box2 : CountCover :=
  ⟨⟨⟨(293/840), (7/20)⟩, ⟨(-77271/100000), (20041/50000)⟩, (399/2500), (89191/100000), (42253/100000), (6339/10000), (399/2500), (13053/100000), (142828809/125000000), ⟨(4765935793/10000000000), (4879959017/10000000000)⟩, ⟨(-377079313202607/1000000000000000), (97799258659697/500000000000000)⟩⟩,
   [⟨⟨(293/840), (1563/4480)⟩, [strip293Cell8, strip293Cell9, strip293Cell10, strip293Cell12, strip293Cell13, strip293Cell22, strip293Cell34, strip293Cell35]⟩,
    ⟨⟨(1563/4480), (67/192)⟩, [strip293Cell8, strip293Cell9, strip293Cell10, strip293Cell12, strip293Cell14, strip293Cell22, strip293Cell34, strip293Cell35]⟩,
    ⟨⟨(67/192), (4691/13440)⟩, [strip293Cell8, strip293Cell9, strip293Cell10, strip293Cell12, strip293Cell15, strip293Cell22, strip293Cell34, strip293Cell35]⟩,
    ⟨⟨(4691/13440), (391/1120)⟩, [strip293Cell8, strip293Cell9, strip293Cell10, strip293Cell12, strip293Cell16, strip293Cell22, strip293Cell34, strip293Cell35]⟩,
    ⟨⟨(391/1120), (4693/13440)⟩, [strip293Cell8, strip293Cell9, strip293Cell10, strip293Cell17, strip293Cell18, strip293Cell22, strip293Cell34, strip293Cell35]⟩,
    ⟨⟨(4693/13440), (2347/6720)⟩, [strip293Cell8, strip293Cell9, strip293Cell10, strip293Cell17, strip293Cell19, strip293Cell22, strip293Cell34, strip293Cell35]⟩,
    ⟨⟨(2347/6720), (313/896)⟩, [strip293Cell8, strip293Cell9, strip293Cell10, strip293Cell17, strip293Cell20, strip293Cell22, strip293Cell34, strip293Cell35]⟩,
    ⟨⟨(313/896), (587/1680)⟩, [strip293Cell8, strip293Cell9, strip293Cell10, strip293Cell17, strip293Cell21, strip293Cell22, strip293Cell34, strip293Cell35]⟩,
    ⟨⟨(587/1680), (671/1920)⟩, [strip293Cell8, strip293Cell9, strip293Cell11, strip293Cell23, strip293Cell24, strip293Cell33, strip293Cell34, strip293Cell35]⟩,
    ⟨⟨(671/1920), (783/2240)⟩, [strip293Cell8, strip293Cell9, strip293Cell11, strip293Cell23, strip293Cell25, strip293Cell33, strip293Cell34, strip293Cell35]⟩,
    ⟨⟨(783/2240), (4699/13440)⟩, [strip293Cell8, strip293Cell9, strip293Cell11, strip293Cell23, strip293Cell26, strip293Cell33, strip293Cell34, strip293Cell35]⟩,
    ⟨⟨(4699/13440), (235/672)⟩, [strip293Cell8, strip293Cell9, strip293Cell11, strip293Cell23, strip293Cell27, strip293Cell33, strip293Cell34, strip293Cell35]⟩,
    ⟨⟨(235/672), (1567/4480)⟩, [strip293Cell8, strip293Cell9, strip293Cell11, strip293Cell28, strip293Cell29, strip293Cell33, strip293Cell34, strip293Cell35]⟩,
    ⟨⟨(1567/4480), (2351/6720)⟩, [strip293Cell8, strip293Cell9, strip293Cell11, strip293Cell28, strip293Cell30, strip293Cell33, strip293Cell34, strip293Cell35]⟩,
    ⟨⟨(2351/6720), (4703/13440)⟩, [strip293Cell8, strip293Cell9, strip293Cell11, strip293Cell28, strip293Cell31, strip293Cell33, strip293Cell34, strip293Cell35]⟩,
    ⟨⟨(4703/13440), (7/20)⟩, [strip293Cell8, strip293Cell9, strip293Cell11, strip293Cell28, strip293Cell32, strip293Cell33, strip293Cell34, strip293Cell35]⟩]⟩

theorem strip293Box2_checked : strip293Box2.check 15 = true := by decide +kernel

def strip293Box3 : CountCover :=
  ⟨⟨⟨(293/840), (7/20)⟩, ⟨(40081/100000), (14011/12500)⟩, (2397/25000), (11677/12500), (3649/10000), (28487/50000), (2397/25000), (799/10000), (142828809/125000000), ⟨(4765935793/10000000000), (37783111/78125000)⟩, ⟨(191023472519233/1000000000000000), (529379168221/976562500000)⟩⟩,
   [⟨⟨(293/840), (7/20)⟩, [strip293Cell36, strip293Cell37]⟩]⟩

theorem strip293Box3_checked : strip293Box3.check 15 = true := by decide +kernel

def strip293Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip293Box0, strip293Box0_checked⟩,
   ⟨strip293Box1, strip293Box1_checked⟩,
   ⟨strip293Box2, strip293Box2_checked⟩,
   ⟨strip293Box3, strip293Box3_checked⟩]

end Sharp.Step15.CountPlacement
