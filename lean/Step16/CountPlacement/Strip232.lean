module

public import Step16.Cover.Strip232

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip232Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(29/105), (442516542942571/1600000000000000)⟩, ⟨(-1/2), (-3/8)⟩, strip232From0.certified 0 (by decide +kernel)⟩

def strip232Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(29/105), (233/840)⟩, ⟨(-3/8), (-5/16)⟩, strip232From0.certified 1 (by decide +kernel)⟩

def strip232Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(29/105), (233/840)⟩, ⟨(-5/16), (-1/4)⟩, strip232From0.certified 2 (by decide +kernel)⟩

def strip232Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(29/105), (233/840)⟩, ⟨(-1/4), 0⟩, strip232From0.certified 3 (by decide +kernel)⟩

def strip232Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(29/105), (233/840)⟩, ⟨0, (1/16)⟩, strip232From0.certified 4 (by decide +kernel)⟩

def strip232Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(17686356804431/64000000000000), (744213492893051/2688000000000000)⟩, ⟨(1/16), (3/32)⟩, strip232From0.certified 5 (by decide +kernel)⟩

def strip232Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(744213492893051/2688000000000000), (233/840)⟩, ⟨(1/16), (3/32)⟩, strip232From0.certified 6 (by decide +kernel)⟩

def strip232Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(29/105), (233/840)⟩, ⟨0, (1/4)⟩, strip232From0.certified 7 (by decide +kernel)⟩

def strip232Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(29/105), (233/840)⟩, ⟨(1/4), (1/2)⟩, strip232From0.certified 8 (by decide +kernel)⟩

def strip232Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(29/105), (233/840)⟩, ⟨(-1/2), 0⟩, strip232From0.certified 9 (by decide +kernel)⟩

def strip232Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(29/105), (233/840)⟩, ⟨0, (1/8)⟩, strip232From0.certified 10 (by decide +kernel)⟩

def strip232Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(29/105), (31/112)⟩, ⟨(1/8), (5/32)⟩, strip232From0.certified 11 (by decide +kernel)⟩

def strip232Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(29/105), (929/3360)⟩, ⟨(5/32), (11/64)⟩, strip232From0.certified 12 (by decide +kernel)⟩

def strip232Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(29/105), (619/2240)⟩, ⟨(11/64), (3/16)⟩, strip232From0.certified 13 (by decide +kernel)⟩

def strip232Cell14 : CountRectangle :=
  ⟨14, 4, ⟨(619/2240), (929/3360)⟩, ⟨(11/64), (3/16)⟩, strip232From0.certified 14 (by decide +kernel)⟩

def strip232Cell15 : CountRectangle :=
  ⟨15, 4, ⟨(929/3360), (31/112)⟩, ⟨(5/32), (11/64)⟩, strip232From0.certified 15 (by decide +kernel)⟩

def strip232Cell16 : CountRectangle :=
  ⟨16, 4, ⟨(929/3360), (1859/6720)⟩, ⟨(11/64), (3/16)⟩, strip232From16.certified 0 (by decide +kernel)⟩

def strip232Cell17 : CountRectangle :=
  ⟨17, 4, ⟨(1859/6720), (31/112)⟩, ⟨(11/64), (3/16)⟩, strip232From16.certified 1 (by decide +kernel)⟩

def strip232Cell18 : CountRectangle :=
  ⟨18, 4, ⟨(31/112), (233/840)⟩, ⟨(1/8), (5/32)⟩, strip232From16.certified 2 (by decide +kernel)⟩

def strip232Cell19 : CountRectangle :=
  ⟨19, 4, ⟨(31/112), (133/480)⟩, ⟨(5/32), (11/64)⟩, strip232From16.certified 3 (by decide +kernel)⟩

def strip232Cell20 : CountRectangle :=
  ⟨20, 4, ⟨(31/112), (1861/6720)⟩, ⟨(11/64), (3/16)⟩, strip232From16.certified 4 (by decide +kernel)⟩

def strip232Cell21 : CountRectangle :=
  ⟨21, 4, ⟨(1861/6720), (133/480)⟩, ⟨(11/64), (3/16)⟩, strip232From16.certified 5 (by decide +kernel)⟩

def strip232Cell22 : CountRectangle :=
  ⟨22, 4, ⟨(133/480), (233/840)⟩, ⟨(5/32), (11/64)⟩, strip232From16.certified 6 (by decide +kernel)⟩

def strip232Cell23 : CountRectangle :=
  ⟨23, 4, ⟨(133/480), (621/2240)⟩, ⟨(11/64), (3/16)⟩, strip232From16.certified 7 (by decide +kernel)⟩

def strip232Cell24 : CountRectangle :=
  ⟨24, 4, ⟨(621/2240), (233/840)⟩, ⟨(11/64), (3/16)⟩, strip232From16.certified 8 (by decide +kernel)⟩

def strip232Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(29/105), (619/2240)⟩, ⟨(-13/16), (-51/64)⟩, strip232From16.certified 9 (by decide +kernel)⟩

def strip232Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(619/2240), (929/3360)⟩, ⟨(-13/16), (-51/64)⟩, strip232From16.certified 10 (by decide +kernel)⟩

def strip232Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(29/105), (929/3360)⟩, ⟨(-51/64), (-25/32)⟩, strip232From16.certified 11 (by decide +kernel)⟩

def strip232Cell28 : CountRectangle :=
  ⟨28, 5, ⟨(929/3360), (177/640)⟩, ⟨(-13/16), (-51/64)⟩, strip232From16.certified 12 (by decide +kernel)⟩

def strip232Cell29 : CountRectangle :=
  ⟨29, 5, ⟨(177/640), (1859/6720)⟩, ⟨(-13/16), (-51/64)⟩, strip232From16.certified 13 (by decide +kernel)⟩

def strip232Cell30 : CountRectangle :=
  ⟨30, 5, ⟨(1859/6720), (3719/13440)⟩, ⟨(-13/16), (-51/64)⟩, strip232From16.certified 14 (by decide +kernel)⟩

def strip232Cell31 : CountRectangle :=
  ⟨31, 5, ⟨(3719/13440), (31/112)⟩, ⟨(-13/16), (-51/64)⟩, strip232From16.certified 15 (by decide +kernel)⟩

def strip232Cell32 : CountRectangle :=
  ⟨32, 5, ⟨(929/3360), (31/112)⟩, ⟨(-51/64), (-25/32)⟩, strip232From32.certified 0 (by decide +kernel)⟩

def strip232Cell33 : CountRectangle :=
  ⟨33, 5, ⟨(29/105), (31/112)⟩, ⟨(-25/32), (-3/4)⟩, strip232From32.certified 1 (by decide +kernel)⟩

def strip232Cell34 : CountRectangle :=
  ⟨34, 5, ⟨(31/112), (3721/13440)⟩, ⟨(-13/16), (-51/64)⟩, strip232From32.certified 2 (by decide +kernel)⟩

def strip232Cell35 : CountRectangle :=
  ⟨35, 5, ⟨(3721/13440), (1861/6720)⟩, ⟨(-13/16), (-51/64)⟩, strip232From32.certified 3 (by decide +kernel)⟩

def strip232Cell36 : CountRectangle :=
  ⟨36, 5, ⟨(1861/6720), (1241/4480)⟩, ⟨(-13/16), (-51/64)⟩, strip232From32.certified 4 (by decide +kernel)⟩

def strip232Cell37 : CountRectangle :=
  ⟨37, 5, ⟨(1241/4480), (133/480)⟩, ⟨(-13/16), (-51/64)⟩, strip232From32.certified 5 (by decide +kernel)⟩

def strip232Cell38 : CountRectangle :=
  ⟨38, 5, ⟨(31/112), (133/480)⟩, ⟨(-51/64), (-25/32)⟩, strip232From32.certified 6 (by decide +kernel)⟩

def strip232Cell39 : CountRectangle :=
  ⟨39, 5, ⟨(133/480), (745/2688)⟩, ⟨(-13/16), (-51/64)⟩, strip232From32.certified 7 (by decide +kernel)⟩

def strip232Cell40 : CountRectangle :=
  ⟨40, 5, ⟨(745/2688), (621/2240)⟩, ⟨(-13/16), (-51/64)⟩, strip232From32.certified 8 (by decide +kernel)⟩

def strip232Cell41 : CountRectangle :=
  ⟨41, 5, ⟨(621/2240), (3727/13440)⟩, ⟨(-13/16), (-51/64)⟩, strip232From32.certified 9 (by decide +kernel)⟩

def strip232Cell42 : CountRectangle :=
  ⟨42, 5, ⟨(3727/13440), (233/840)⟩, ⟨(-13/16), (-51/64)⟩, strip232From32.certified 10 (by decide +kernel)⟩

def strip232Cell43 : CountRectangle :=
  ⟨43, 5, ⟨(133/480), (233/840)⟩, ⟨(-51/64), (-25/32)⟩, strip232From32.certified 11 (by decide +kernel)⟩

def strip232Cell44 : CountRectangle :=
  ⟨44, 5, ⟨(31/112), (233/840)⟩, ⟨(-25/32), (-3/4)⟩, strip232From32.certified 12 (by decide +kernel)⟩

def strip232Cell45 : CountRectangle :=
  ⟨45, 5, ⟨(29/105), (233/840)⟩, ⟨(-3/4), (-1/2)⟩, strip232From32.certified 13 (by decide +kernel)⟩

def strip232Cell46 : CountRectangle :=
  ⟨46, 5, ⟨(29/105), (233/840)⟩, ⟨(-1/2), 0⟩, strip232From32.certified 14 (by decide +kernel)⟩

def strip232Cell47 : CountRectangle :=
  ⟨47, 5, ⟨(29/105), (233/840)⟩, ⟨(-1/2), (-1/4)⟩, strip232From32.certified 15 (by decide +kernel)⟩

def strip232Cell48 : CountRectangle :=
  ⟨48, 5, ⟨(29/105), (233/840)⟩, ⟨(-1/4), 0⟩, strip232From48.certified 0 (by decide +kernel)⟩

def strip232Cell49 : CountRectangle :=
  ⟨49, 5, ⟨(29/105), (233/840)⟩, ⟨0, (1/2)⟩, strip232From48.certified 1 (by decide +kernel)⟩

def strip232Box0 : CountCover :=
  ⟨⟨⟨(29/105), (233/840)⟩, ⟨(-34473/20000), (-80313/100000)⟩, (12053/50000), (691/800), (55817/100000), (83161/100000), (12053/50000), (15029/100000), (236327443625177205082448254600488013172322993335117/180781739244555624302356833186589216959350000000000), ⟨(17884487/40000000), (2321136627/5000000000)⟩, ⟨(-80016542942571/100000000000000), (-1436356804431/4000000000000)⟩⟩,
   [⟨⟨(29/105), (17686356804431/64000000000000)⟩, [strip232Cell0, strip232Cell1, strip232Cell2, strip232Cell3, strip232Cell4]⟩,
    ⟨⟨(17686356804431/64000000000000), (442516542942571/1600000000000000)⟩, [strip232Cell0, strip232Cell1, strip232Cell2, strip232Cell3, strip232Cell4, strip232Cell5]⟩,
    ⟨⟨(442516542942571/1600000000000000), (744213492893051/2688000000000000)⟩, [strip232Cell1, strip232Cell2, strip232Cell3, strip232Cell4, strip232Cell5]⟩,
    ⟨⟨(744213492893051/2688000000000000), (233/840)⟩, [strip232Cell1, strip232Cell2, strip232Cell3, strip232Cell4, strip232Cell6]⟩]⟩

theorem strip232Box0_checked : strip232Box0.check 16 = true := by decide +kernel

def strip232Box1 : CountCover :=
  ⟨⟨⟨(29/105), (233/840)⟩, ⟨(-40157/50000), (17039/50000)⟩, (14357/100000), (11491/12500), (10443/25000), (2651/4000), (14357/100000), (8907/100000), (33101095064557339575553056834914559016221219480315880042373/24989187298769896642454448786802631055196383994837500000000), ⟨(17884487/40000000), (572022023/1250000000)⟩, ⟨(-22970688377611/62500000000000), (9746683249897/62500000000000)⟩⟩,
   [⟨⟨(29/105), (233/840)⟩, [strip232Cell7, strip232Cell8, strip232Cell9]⟩]⟩

theorem strip232Box1_checked : strip232Box1.check 16 = true := by decide +kernel

def strip232Box2 : CountCover :=
  ⟨⟨⟨(29/105), (233/840)⟩, ⟨(-40157/50000), (17039/50000)⟩, (21101/100000), (88183/100000), (3121/6250), (75049/100000), (21101/100000), (6501/50000), (4436117636089425507991205728962739738816527899069573718433/3378534905362495609043229141284458294653951908775000000000), ⟨(17884487/40000000), (4622000483/10000000000)⟩, ⟨(-185605673395831/500000000000000), (78754266229837/500000000000000)⟩⟩,
   [⟨⟨(29/105), (619/2240)⟩, [strip232Cell10, strip232Cell11, strip232Cell12, strip232Cell13, strip232Cell25, strip232Cell27, strip232Cell33, strip232Cell45, strip232Cell46]⟩,
    ⟨⟨(619/2240), (929/3360)⟩, [strip232Cell10, strip232Cell11, strip232Cell12, strip232Cell14, strip232Cell26, strip232Cell27, strip232Cell33, strip232Cell45, strip232Cell46]⟩,
    ⟨⟨(929/3360), (177/640)⟩, [strip232Cell10, strip232Cell11, strip232Cell15, strip232Cell16, strip232Cell28, strip232Cell32, strip232Cell33, strip232Cell45, strip232Cell46]⟩,
    ⟨⟨(177/640), (1859/6720)⟩, [strip232Cell10, strip232Cell11, strip232Cell15, strip232Cell16, strip232Cell29, strip232Cell32, strip232Cell33, strip232Cell45, strip232Cell46]⟩,
    ⟨⟨(1859/6720), (3719/13440)⟩, [strip232Cell10, strip232Cell11, strip232Cell15, strip232Cell17, strip232Cell30, strip232Cell32, strip232Cell33, strip232Cell45, strip232Cell46]⟩,
    ⟨⟨(3719/13440), (31/112)⟩, [strip232Cell10, strip232Cell11, strip232Cell15, strip232Cell17, strip232Cell31, strip232Cell32, strip232Cell33, strip232Cell45, strip232Cell46]⟩,
    ⟨⟨(31/112), (3721/13440)⟩, [strip232Cell10, strip232Cell18, strip232Cell19, strip232Cell20, strip232Cell34, strip232Cell38, strip232Cell44, strip232Cell45, strip232Cell46]⟩,
    ⟨⟨(3721/13440), (1861/6720)⟩, [strip232Cell10, strip232Cell18, strip232Cell19, strip232Cell20, strip232Cell35, strip232Cell38, strip232Cell44, strip232Cell45, strip232Cell46]⟩,
    ⟨⟨(1861/6720), (1241/4480)⟩, [strip232Cell10, strip232Cell18, strip232Cell19, strip232Cell21, strip232Cell36, strip232Cell38, strip232Cell44, strip232Cell45, strip232Cell46]⟩,
    ⟨⟨(1241/4480), (133/480)⟩, [strip232Cell10, strip232Cell18, strip232Cell19, strip232Cell21, strip232Cell37, strip232Cell38, strip232Cell44, strip232Cell45, strip232Cell46]⟩,
    ⟨⟨(133/480), (745/2688)⟩, [strip232Cell10, strip232Cell18, strip232Cell22, strip232Cell23, strip232Cell39, strip232Cell43, strip232Cell44, strip232Cell45, strip232Cell46]⟩,
    ⟨⟨(745/2688), (621/2240)⟩, [strip232Cell10, strip232Cell18, strip232Cell22, strip232Cell23, strip232Cell40, strip232Cell43, strip232Cell44, strip232Cell45, strip232Cell46]⟩,
    ⟨⟨(621/2240), (3727/13440)⟩, [strip232Cell10, strip232Cell18, strip232Cell22, strip232Cell24, strip232Cell41, strip232Cell43, strip232Cell44, strip232Cell45, strip232Cell46]⟩,
    ⟨⟨(3727/13440), (233/840)⟩, [strip232Cell10, strip232Cell18, strip232Cell22, strip232Cell24, strip232Cell42, strip232Cell43, strip232Cell44, strip232Cell45, strip232Cell46]⟩]⟩

theorem strip232Box2_checked : strip232Box2.check 16 = true := by decide +kernel

def strip232Box3 : CountCover :=
  ⟨⟨⟨(29/105), (233/840)⟩, ⟨(34077/100000), (37117/25000)⟩, (26831/100000), (10571/12500), (58643/100000), (8573/10000), (26831/100000), (4251/25000), (116707554812127103847186241039687243106321880278921/89521954462128966626866685475923689182175000000000), ⟨(17884487/40000000), (582572601/1250000000)⟩, ⟨(609449663499/4000000000000), (21623347231317/31250000000000)⟩⟩,
   [⟨⟨(29/105), (233/840)⟩, [strip232Cell47, strip232Cell48, strip232Cell49]⟩]⟩

theorem strip232Box3_checked : strip232Box3.check 16 = true := by decide +kernel

def strip232Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip232Box0, strip232Box0_checked⟩,
   ⟨strip232Box1, strip232Box1_checked⟩,
   ⟨strip232Box2, strip232Box2_checked⟩,
   ⟨strip232Box3, strip232Box3_checked⟩]

end Sharp.Step16.CountPlacement
