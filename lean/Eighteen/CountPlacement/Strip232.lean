module

public import Eighteen.Cover.Strip232

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip232Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(29/105), (553182563124903/2000000000000000)⟩, ⟨0, (1/8)⟩, strip232From0.certified 0 (by decide +kernel)⟩

def strip232Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(29/105), (31/112)⟩, ⟨(1/8), (3/16)⟩, strip232From0.certified 1 (by decide +kernel)⟩

def strip232Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(31/112), (233/840)⟩, ⟨(1/8), (3/16)⟩, strip232From0.certified 2 (by decide +kernel)⟩

def strip232Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(29/105), (929/3360)⟩, ⟨(3/16), (13/64)⟩, strip232From0.certified 3 (by decide +kernel)⟩

def strip232Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(29/105), (3713/13440)⟩, ⟨(13/64), (7/32)⟩, strip232From0.certified 4 (by decide +kernel)⟩

def strip232Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(3713/13440), (619/2240)⟩, ⟨(13/64), (7/32)⟩, strip232From0.certified 5 (by decide +kernel)⟩

def strip232Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(619/2240), (743/2688)⟩, ⟨(13/64), (7/32)⟩, strip232From0.certified 6 (by decide +kernel)⟩

def strip232Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(743/2688), (929/3360)⟩, ⟨(13/64), (7/32)⟩, strip232From0.certified 7 (by decide +kernel)⟩

def strip232Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(929/3360), (31/112)⟩, ⟨(3/16), (13/64)⟩, strip232From0.certified 8 (by decide +kernel)⟩

def strip232Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(929/3360), (177/640)⟩, ⟨(13/64), (7/32)⟩, strip232From0.certified 9 (by decide +kernel)⟩

def strip232Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(177/640), (1859/6720)⟩, ⟨(13/64), (7/32)⟩, strip232From0.certified 10 (by decide +kernel)⟩

def strip232Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(1859/6720), (31/112)⟩, ⟨(13/64), (7/32)⟩, strip232From0.certified 11 (by decide +kernel)⟩

def strip232Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(29/105), (929/3360)⟩, ⟨(-25/32), (-3/4)⟩, strip232From0.certified 12 (by decide +kernel)⟩

def strip232Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(929/3360), (31/112)⟩, ⟨(-25/32), (-3/4)⟩, strip232From0.certified 13 (by decide +kernel)⟩

def strip232Cell14 : CountRectangle :=
  ⟨14, 4, ⟨(31/112), (133/480)⟩, ⟨(3/16), (13/64)⟩, strip232From0.certified 14 (by decide +kernel)⟩

def strip232Cell15 : CountRectangle :=
  ⟨15, 4, ⟨(31/112), (1861/6720)⟩, ⟨(13/64), (7/32)⟩, strip232From0.certified 15 (by decide +kernel)⟩

def strip232Cell16 : CountRectangle :=
  ⟨16, 4, ⟨(1861/6720), (133/480)⟩, ⟨(13/64), (7/32)⟩, strip232From16.certified 0 (by decide +kernel)⟩

def strip232Cell17 : CountRectangle :=
  ⟨17, 4, ⟨(133/480), (233/840)⟩, ⟨(3/16), (13/64)⟩, strip232From16.certified 1 (by decide +kernel)⟩

def strip232Cell18 : CountRectangle :=
  ⟨18, 4, ⟨(133/480), (621/2240)⟩, ⟨(13/64), (7/32)⟩, strip232From16.certified 2 (by decide +kernel)⟩

def strip232Cell19 : CountRectangle :=
  ⟨19, 4, ⟨(621/2240), (233/840)⟩, ⟨(13/64), (7/32)⟩, strip232From16.certified 3 (by decide +kernel)⟩

def strip232Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(31/112), (133/480)⟩, ⟨(-25/32), (-3/4)⟩, strip232From16.certified 4 (by decide +kernel)⟩

def strip232Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(133/480), (233/840)⟩, ⟨(-25/32), (-3/4)⟩, strip232From16.certified 5 (by decide +kernel)⟩

def strip232Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(29/105), (31/112)⟩, ⟨(-3/4), (-11/16)⟩, strip232From16.certified 6 (by decide +kernel)⟩

def strip232Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(31/112), (233/840)⟩, ⟨(-3/4), (-11/16)⟩, strip232From16.certified 7 (by decide +kernel)⟩

def strip232Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(29/105), (233/840)⟩, ⟨(-11/16), (-5/8)⟩, strip232From16.certified 8 (by decide +kernel)⟩

def strip232Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(29/105), (233/840)⟩, ⟨(-5/8), (-1/2)⟩, strip232From16.certified 9 (by decide +kernel)⟩

def strip232Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(29/105), (233/840)⟩, ⟨(-1/2), (-3/8)⟩, strip232From16.certified 10 (by decide +kernel)⟩

def strip232Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(29/105), (233/840)⟩, ⟨(-3/8), (-1/4)⟩, strip232From16.certified 11 (by decide +kernel)⟩

def strip232Cell28 : CountRectangle :=
  ⟨28, 5, ⟨(29/105), (2488917150700939/9000000000000000)⟩, ⟨(-1/2), (-3/8)⟩, strip232From16.certified 12 (by decide +kernel)⟩

def strip232Cell29 : CountRectangle :=
  ⟨29, 5, ⟨(29/105), (31/112)⟩, ⟨(-3/8), (-5/16)⟩, strip232From16.certified 13 (by decide +kernel)⟩

def strip232Cell30 : CountRectangle :=
  ⟨30, 5, ⟨(31/112), (233/840)⟩, ⟨(-3/8), (-5/16)⟩, strip232From16.certified 14 (by decide +kernel)⟩

def strip232Cell31 : CountRectangle :=
  ⟨31, 5, ⟨(29/105), (233/840)⟩, ⟨(-5/16), (-1/4)⟩, strip232From16.certified 15 (by decide +kernel)⟩

def strip232Cell32 : CountRectangle :=
  ⟨32, 5, ⟨(29/105), (233/840)⟩, ⟨(-1/4), 0⟩, strip232From32.certified 0 (by decide +kernel)⟩

def strip232Cell33 : CountRectangle :=
  ⟨33, 5, ⟨(29/105), (233/840)⟩, ⟨0, (1/8)⟩, strip232From32.certified 1 (by decide +kernel)⟩

def strip232Cell34 : CountRectangle :=
  ⟨34, 5, ⟨(2488241854756933/9000000000000000), (34892692983298531/126000000000000000)⟩, ⟨(1/8), (3/16)⟩, strip232From32.certified 2 (by decide +kernel)⟩

def strip232Cell35 : CountRectangle :=
  ⟨35, 5, ⟨(34892692983298531/126000000000000000), (233/840)⟩, ⟨(1/8), (3/16)⟩, strip232From32.certified 3 (by decide +kernel)⟩

def strip232Cell36 : CountRectangle :=
  ⟨36, 5, ⟨(29/105), (233/840)⟩, ⟨0, (1/2)⟩, strip232From32.certified 4 (by decide +kernel)⟩

def strip232Cell37 : CountRectangle :=
  ⟨37, 6, ⟨(29/105), (233/840)⟩, ⟨(-1/2), 0⟩, strip232From32.certified 5 (by decide +kernel)⟩

def strip232Box0 : CountCover :=
  ⟨⟨⟨(29/105), (233/840)⟩, ⟨(-184683/100000), (-38143/50000)⟩, (23773/100000), (22069/25000), (25933/50000), (78091/100000), (23773/100000), (14371/100000), (21081057183302685816433842037655701079652675023663772176757/16089228122327063178625671743159246274406117495881250000000), ⟨(17884487/40000000), (4622207069/10000000000)⟩, ⟨(-853643068124127/1000000000000000), (-682167987641/2000000000000)⟩⟩,
   [⟨⟨(29/105), (3713/13440)⟩, [strip232Cell0, strip232Cell1, strip232Cell3, strip232Cell4, strip232Cell12, strip232Cell22, strip232Cell24, strip232Cell25, strip232Cell26, strip232Cell27]⟩,
    ⟨⟨(3713/13440), (619/2240)⟩, [strip232Cell0, strip232Cell1, strip232Cell3, strip232Cell5, strip232Cell12, strip232Cell22, strip232Cell24, strip232Cell25, strip232Cell26, strip232Cell27]⟩,
    ⟨⟨(619/2240), (743/2688)⟩, [strip232Cell0, strip232Cell1, strip232Cell3, strip232Cell6, strip232Cell12, strip232Cell22, strip232Cell24, strip232Cell25, strip232Cell26, strip232Cell27]⟩,
    ⟨⟨(743/2688), (929/3360)⟩, [strip232Cell0, strip232Cell1, strip232Cell3, strip232Cell7, strip232Cell12, strip232Cell22, strip232Cell24, strip232Cell25, strip232Cell26, strip232Cell27]⟩,
    ⟨⟨(929/3360), (177/640)⟩, [strip232Cell0, strip232Cell1, strip232Cell8, strip232Cell9, strip232Cell13, strip232Cell22, strip232Cell24, strip232Cell25, strip232Cell26, strip232Cell27]⟩,
    ⟨⟨(177/640), (553182563124903/2000000000000000)⟩, [strip232Cell0, strip232Cell1, strip232Cell8, strip232Cell10, strip232Cell13, strip232Cell22, strip232Cell24, strip232Cell25, strip232Cell26, strip232Cell27]⟩,
    ⟨⟨(553182563124903/2000000000000000), (1859/6720)⟩, [strip232Cell1, strip232Cell8, strip232Cell10, strip232Cell13, strip232Cell22, strip232Cell24, strip232Cell25, strip232Cell26, strip232Cell27]⟩,
    ⟨⟨(1859/6720), (31/112)⟩, [strip232Cell1, strip232Cell8, strip232Cell11, strip232Cell13, strip232Cell22, strip232Cell24, strip232Cell25, strip232Cell26, strip232Cell27]⟩,
    ⟨⟨(31/112), (1861/6720)⟩, [strip232Cell2, strip232Cell14, strip232Cell15, strip232Cell20, strip232Cell23, strip232Cell24, strip232Cell25, strip232Cell26, strip232Cell27]⟩,
    ⟨⟨(1861/6720), (133/480)⟩, [strip232Cell2, strip232Cell14, strip232Cell16, strip232Cell20, strip232Cell23, strip232Cell24, strip232Cell25, strip232Cell26, strip232Cell27]⟩,
    ⟨⟨(133/480), (621/2240)⟩, [strip232Cell2, strip232Cell17, strip232Cell18, strip232Cell21, strip232Cell23, strip232Cell24, strip232Cell25, strip232Cell26, strip232Cell27]⟩,
    ⟨⟨(621/2240), (233/840)⟩, [strip232Cell2, strip232Cell17, strip232Cell19, strip232Cell21, strip232Cell23, strip232Cell24, strip232Cell25, strip232Cell26, strip232Cell27]⟩]⟩

theorem strip232Box0_checked : strip232Box0.check 18 = true := by decide +kernel

def strip232Box1 : CountCover :=
  ⟨⟨⟨(29/105), (233/840)⟩, ⟨(-76287/100000), (32111/100000)⟩, (24253/100000), (22001/25000), (3207/6250), (18997/25000), (24253/100000), (14617/100000), (15986020403731912746629229496780995198396142445848920793280401/12205990364598849148611418999905632346169441773234300000000000), ⟨(17884487/40000000), (2312545397/5000000000)⟩, ⟨(-176417150700939/500000000000000), (74258145243067/500000000000000)⟩⟩,
   [⟨⟨(29/105), (2488241854756933/9000000000000000)⟩, [strip232Cell28, strip232Cell29, strip232Cell31, strip232Cell32, strip232Cell33]⟩,
    ⟨⟨(2488241854756933/9000000000000000), (2488917150700939/9000000000000000)⟩, [strip232Cell28, strip232Cell29, strip232Cell31, strip232Cell32, strip232Cell33, strip232Cell34]⟩,
    ⟨⟨(2488917150700939/9000000000000000), (31/112)⟩, [strip232Cell29, strip232Cell31, strip232Cell32, strip232Cell33, strip232Cell34]⟩,
    ⟨⟨(31/112), (34892692983298531/126000000000000000)⟩, [strip232Cell30, strip232Cell31, strip232Cell32, strip232Cell33, strip232Cell34]⟩,
    ⟨⟨(34892692983298531/126000000000000000), (233/840)⟩, [strip232Cell30, strip232Cell31, strip232Cell32, strip232Cell33, strip232Cell35]⟩]⟩

theorem strip232Box1_checked : strip232Box1.check 18 = true := by decide +kernel

def strip232Box2 : CountCover :=
  ⟨⟨⟨(29/105), (233/840)⟩, ⟨(3211/10000), (130031/100000)⟩, (5729/50000), (94321/100000), (40011/100000), (4157/6250), (5729/50000), (7089/100000), (3438155122152999361372203187716649759467479074976737/2587577264041015264058705673595334097869100000000000), ⟨(17884487/40000000), (1136899059/2500000000)⟩, ⟨(57427087757/400000000000), (147832121540829/250000000000000)⟩⟩,
   [⟨⟨(29/105), (233/840)⟩, [strip232Cell36, strip232Cell37]⟩]⟩

theorem strip232Box2_checked : strip232Box2.check 18 = true := by decide +kernel

def strip232Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip232Box0, strip232Box0_checked⟩,
   ⟨strip232Box1, strip232Box1_checked⟩,
   ⟨strip232Box2, strip232Box2_checked⟩]

end Sharp.Eighteen.CountPlacement
