module

public import Eighteen.Cover.Strip261

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip261Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(87/280), (131/420)⟩, ⟨(-1/2), 0⟩, strip261From0.certified 0 (by decide +kernel)⟩

def strip261Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(87/280), (523/1680)⟩, ⟨0, (1/16)⟩, strip261From0.certified 1 (by decide +kernel)⟩

def strip261Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(523/1680), (131/420)⟩, ⟨0, (1/16)⟩, strip261From0.certified 2 (by decide +kernel)⟩

def strip261Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(87/280), (523/1680)⟩, ⟨(1/16), (1/8)⟩, strip261From0.certified 3 (by decide +kernel)⟩

def strip261Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(523/1680), (131/420)⟩, ⟨(1/16), (1/8)⟩, strip261From0.certified 4 (by decide +kernel)⟩

def strip261Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(87/280), (209/672)⟩, ⟨(1/8), (5/32)⟩, strip261From0.certified 5 (by decide +kernel)⟩

def strip261Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(209/672), (523/1680)⟩, ⟨(1/8), (5/32)⟩, strip261From0.certified 6 (by decide +kernel)⟩

def strip261Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(87/280), (209/672)⟩, ⟨(5/32), (3/16)⟩, strip261From0.certified 7 (by decide +kernel)⟩

def strip261Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(209/672), (523/1680)⟩, ⟨(5/32), (3/16)⟩, strip261From0.certified 8 (by decide +kernel)⟩

def strip261Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(523/1680), (349/1120)⟩, ⟨(1/8), (5/32)⟩, strip261From0.certified 9 (by decide +kernel)⟩

def strip261Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(349/1120), (131/420)⟩, ⟨(1/8), (5/32)⟩, strip261From0.certified 10 (by decide +kernel)⟩

def strip261Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(523/1680), (349/1120)⟩, ⟨(5/32), (3/16)⟩, strip261From0.certified 11 (by decide +kernel)⟩

def strip261Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(349/1120), (131/420)⟩, ⟨(5/32), (3/16)⟩, strip261From0.certified 12 (by decide +kernel)⟩

def strip261Cell13 : CountRectangle :=
  ⟨13, 6, ⟨(87/280), (4177/13440)⟩, ⟨(-13/16), (-51/64)⟩, strip261From0.certified 13 (by decide +kernel)⟩

def strip261Cell14 : CountRectangle :=
  ⟨14, 6, ⟨(4177/13440), (2089/6720)⟩, ⟨(-13/16), (-51/64)⟩, strip261From0.certified 14 (by decide +kernel)⟩

def strip261Cell15 : CountRectangle :=
  ⟨15, 6, ⟨(2089/6720), (199/640)⟩, ⟨(-13/16), (-51/64)⟩, strip261From0.certified 15 (by decide +kernel)⟩

def strip261Cell16 : CountRectangle :=
  ⟨16, 6, ⟨(199/640), (209/672)⟩, ⟨(-13/16), (-51/64)⟩, strip261From16.certified 0 (by decide +kernel)⟩

def strip261Cell17 : CountRectangle :=
  ⟨17, 6, ⟨(87/280), (209/672)⟩, ⟨(-51/64), (-25/32)⟩, strip261From16.certified 1 (by decide +kernel)⟩

def strip261Cell18 : CountRectangle :=
  ⟨18, 6, ⟨(209/672), (4181/13440)⟩, ⟨(-13/16), (-51/64)⟩, strip261From16.certified 2 (by decide +kernel)⟩

def strip261Cell19 : CountRectangle :=
  ⟨19, 6, ⟨(4181/13440), (697/2240)⟩, ⟨(-13/16), (-51/64)⟩, strip261From16.certified 3 (by decide +kernel)⟩

def strip261Cell20 : CountRectangle :=
  ⟨20, 6, ⟨(697/2240), (4183/13440)⟩, ⟨(-13/16), (-51/64)⟩, strip261From16.certified 4 (by decide +kernel)⟩

def strip261Cell21 : CountRectangle :=
  ⟨21, 6, ⟨(4183/13440), (523/1680)⟩, ⟨(-13/16), (-51/64)⟩, strip261From16.certified 5 (by decide +kernel)⟩

def strip261Cell22 : CountRectangle :=
  ⟨22, 6, ⟨(209/672), (523/1680)⟩, ⟨(-51/64), (-25/32)⟩, strip261From16.certified 6 (by decide +kernel)⟩

def strip261Cell23 : CountRectangle :=
  ⟨23, 6, ⟨(87/280), (523/1680)⟩, ⟨(-25/32), (-3/4)⟩, strip261From16.certified 7 (by decide +kernel)⟩

def strip261Cell24 : CountRectangle :=
  ⟨24, 6, ⟨(523/1680), (279/896)⟩, ⟨(-13/16), (-51/64)⟩, strip261From16.certified 8 (by decide +kernel)⟩

def strip261Cell25 : CountRectangle :=
  ⟨25, 6, ⟨(279/896), (299/960)⟩, ⟨(-13/16), (-51/64)⟩, strip261From16.certified 9 (by decide +kernel)⟩

def strip261Cell26 : CountRectangle :=
  ⟨26, 6, ⟨(299/960), (4187/13440)⟩, ⟨(-13/16), (-51/64)⟩, strip261From16.certified 10 (by decide +kernel)⟩

def strip261Cell27 : CountRectangle :=
  ⟨27, 6, ⟨(4187/13440), (349/1120)⟩, ⟨(-13/16), (-51/64)⟩, strip261From16.certified 11 (by decide +kernel)⟩

def strip261Cell28 : CountRectangle :=
  ⟨28, 6, ⟨(523/1680), (349/1120)⟩, ⟨(-51/64), (-25/32)⟩, strip261From16.certified 12 (by decide +kernel)⟩

def strip261Cell29 : CountRectangle :=
  ⟨29, 6, ⟨(349/1120), (4189/13440)⟩, ⟨(-13/16), (-51/64)⟩, strip261From16.certified 13 (by decide +kernel)⟩

def strip261Cell30 : CountRectangle :=
  ⟨30, 6, ⟨(4189/13440), (419/1344)⟩, ⟨(-13/16), (-51/64)⟩, strip261From16.certified 14 (by decide +kernel)⟩

def strip261Cell31 : CountRectangle :=
  ⟨31, 6, ⟨(419/1344), (1397/4480)⟩, ⟨(-13/16), (-51/64)⟩, strip261From16.certified 15 (by decide +kernel)⟩

def strip261Cell32 : CountRectangle :=
  ⟨32, 6, ⟨(1397/4480), (131/420)⟩, ⟨(-13/16), (-51/64)⟩, strip261From32.certified 0 (by decide +kernel)⟩

def strip261Cell33 : CountRectangle :=
  ⟨33, 6, ⟨(349/1120), (131/420)⟩, ⟨(-51/64), (-25/32)⟩, strip261From32.certified 1 (by decide +kernel)⟩

def strip261Cell34 : CountRectangle :=
  ⟨34, 6, ⟨(523/1680), (131/420)⟩, ⟨(-25/32), (-3/4)⟩, strip261From32.certified 2 (by decide +kernel)⟩

def strip261Cell35 : CountRectangle :=
  ⟨35, 6, ⟨(87/280), (131/420)⟩, ⟨(-3/4), (-1/2)⟩, strip261From32.certified 3 (by decide +kernel)⟩

def strip261Cell36 : CountRectangle :=
  ⟨36, 6, ⟨(87/280), (131/420)⟩, ⟨(-1/2), 0⟩, strip261From32.certified 4 (by decide +kernel)⟩

def strip261Cell37 : CountRectangle :=
  ⟨37, 6, ⟨(87/280), (131/420)⟩, ⟨0, (1/4)⟩, strip261From32.certified 5 (by decide +kernel)⟩

def strip261Cell38 : CountRectangle :=
  ⟨38, 6, ⟨(87/280), (131/420)⟩, ⟨(1/4), (1/2)⟩, strip261From32.certified 6 (by decide +kernel)⟩

def strip261Box0 : CountCover :=
  ⟨⟨⟨(87/280), (131/420)⟩, ⟨(-5711/3125), (142359/100000)⟩, (2407/12500), (44951/50000), (44709/100000), (2148/3125), (2407/12500), (6771/50000), (893619789642314766095030720697843132074189447019337901618417/728096755107407767045105094513956132513594256480409375000000), ⟨(925572079/2000000000), (1186691723/2500000000)⟩, ⟨(-6777196430053/7812500000000), (168936246994557/250000000000000)⟩⟩,
   [⟨⟨(87/280), (4177/13440)⟩, [strip261Cell0, strip261Cell1, strip261Cell3, strip261Cell5, strip261Cell7, strip261Cell13, strip261Cell17, strip261Cell23, strip261Cell35, strip261Cell36, strip261Cell37, strip261Cell38]⟩,
    ⟨⟨(4177/13440), (2089/6720)⟩, [strip261Cell0, strip261Cell1, strip261Cell3, strip261Cell5, strip261Cell7, strip261Cell14, strip261Cell17, strip261Cell23, strip261Cell35, strip261Cell36, strip261Cell37, strip261Cell38]⟩,
    ⟨⟨(2089/6720), (199/640)⟩, [strip261Cell0, strip261Cell1, strip261Cell3, strip261Cell5, strip261Cell7, strip261Cell15, strip261Cell17, strip261Cell23, strip261Cell35, strip261Cell36, strip261Cell37, strip261Cell38]⟩,
    ⟨⟨(199/640), (209/672)⟩, [strip261Cell0, strip261Cell1, strip261Cell3, strip261Cell5, strip261Cell7, strip261Cell16, strip261Cell17, strip261Cell23, strip261Cell35, strip261Cell36, strip261Cell37, strip261Cell38]⟩,
    ⟨⟨(209/672), (4181/13440)⟩, [strip261Cell0, strip261Cell1, strip261Cell3, strip261Cell6, strip261Cell8, strip261Cell18, strip261Cell22, strip261Cell23, strip261Cell35, strip261Cell36, strip261Cell37, strip261Cell38]⟩,
    ⟨⟨(4181/13440), (697/2240)⟩, [strip261Cell0, strip261Cell1, strip261Cell3, strip261Cell6, strip261Cell8, strip261Cell19, strip261Cell22, strip261Cell23, strip261Cell35, strip261Cell36, strip261Cell37, strip261Cell38]⟩,
    ⟨⟨(697/2240), (4183/13440)⟩, [strip261Cell0, strip261Cell1, strip261Cell3, strip261Cell6, strip261Cell8, strip261Cell20, strip261Cell22, strip261Cell23, strip261Cell35, strip261Cell36, strip261Cell37, strip261Cell38]⟩,
    ⟨⟨(4183/13440), (523/1680)⟩, [strip261Cell0, strip261Cell1, strip261Cell3, strip261Cell6, strip261Cell8, strip261Cell21, strip261Cell22, strip261Cell23, strip261Cell35, strip261Cell36, strip261Cell37, strip261Cell38]⟩,
    ⟨⟨(523/1680), (279/896)⟩, [strip261Cell0, strip261Cell2, strip261Cell4, strip261Cell9, strip261Cell11, strip261Cell24, strip261Cell28, strip261Cell34, strip261Cell35, strip261Cell36, strip261Cell37, strip261Cell38]⟩,
    ⟨⟨(279/896), (299/960)⟩, [strip261Cell0, strip261Cell2, strip261Cell4, strip261Cell9, strip261Cell11, strip261Cell25, strip261Cell28, strip261Cell34, strip261Cell35, strip261Cell36, strip261Cell37, strip261Cell38]⟩,
    ⟨⟨(299/960), (4187/13440)⟩, [strip261Cell0, strip261Cell2, strip261Cell4, strip261Cell9, strip261Cell11, strip261Cell26, strip261Cell28, strip261Cell34, strip261Cell35, strip261Cell36, strip261Cell37, strip261Cell38]⟩,
    ⟨⟨(4187/13440), (349/1120)⟩, [strip261Cell0, strip261Cell2, strip261Cell4, strip261Cell9, strip261Cell11, strip261Cell27, strip261Cell28, strip261Cell34, strip261Cell35, strip261Cell36, strip261Cell37, strip261Cell38]⟩,
    ⟨⟨(349/1120), (4189/13440)⟩, [strip261Cell0, strip261Cell2, strip261Cell4, strip261Cell10, strip261Cell12, strip261Cell29, strip261Cell33, strip261Cell34, strip261Cell35, strip261Cell36, strip261Cell37, strip261Cell38]⟩,
    ⟨⟨(4189/13440), (419/1344)⟩, [strip261Cell0, strip261Cell2, strip261Cell4, strip261Cell10, strip261Cell12, strip261Cell30, strip261Cell33, strip261Cell34, strip261Cell35, strip261Cell36, strip261Cell37, strip261Cell38]⟩,
    ⟨⟨(419/1344), (1397/4480)⟩, [strip261Cell0, strip261Cell2, strip261Cell4, strip261Cell10, strip261Cell12, strip261Cell31, strip261Cell33, strip261Cell34, strip261Cell35, strip261Cell36, strip261Cell37, strip261Cell38]⟩,
    ⟨⟨(1397/4480), (131/420)⟩, [strip261Cell0, strip261Cell2, strip261Cell4, strip261Cell10, strip261Cell12, strip261Cell32, strip261Cell33, strip261Cell34, strip261Cell35, strip261Cell36, strip261Cell37, strip261Cell38]⟩]⟩

theorem strip261Box0_checked : strip261Box0.check 18 = true := by decide +kernel

def strip261Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip261Box0, strip261Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
