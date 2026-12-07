module

public import Step16.Cover.Strip248

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip248Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(31/105), (83/280)⟩, ⟨(-1/2), 0⟩, strip248From0.certified 0 (by decide +kernel)⟩

def strip248Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(31/105), (83/280)⟩, ⟨0, (1/8)⟩, strip248From0.certified 1 (by decide +kernel)⟩

def strip248Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(31/105), (71/240)⟩, ⟨(1/8), (5/32)⟩, strip248From0.certified 2 (by decide +kernel)⟩

def strip248Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(31/105), (331/1120)⟩, ⟨(5/32), (11/64)⟩, strip248From0.certified 3 (by decide +kernel)⟩

def strip248Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(31/105), (189/640)⟩, ⟨(11/64), (3/16)⟩, strip248From0.certified 4 (by decide +kernel)⟩

def strip248Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(189/640), (397/1344)⟩, ⟨(11/64), (3/16)⟩, strip248From0.certified 5 (by decide +kernel)⟩

def strip248Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(397/1344), (3971/13440)⟩, ⟨(11/64), (3/16)⟩, strip248From0.certified 6 (by decide +kernel)⟩

def strip248Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(3971/13440), (331/1120)⟩, ⟨(11/64), (3/16)⟩, strip248From0.certified 7 (by decide +kernel)⟩

def strip248Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(331/1120), (71/240)⟩, ⟨(5/32), (11/64)⟩, strip248From0.certified 8 (by decide +kernel)⟩

def strip248Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(331/1120), (3973/13440)⟩, ⟨(11/64), (3/16)⟩, strip248From0.certified 9 (by decide +kernel)⟩

def strip248Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(3973/13440), (1987/6720)⟩, ⟨(11/64), (3/16)⟩, strip248From0.certified 10 (by decide +kernel)⟩

def strip248Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(1987/6720), (265/896)⟩, ⟨(11/64), (3/16)⟩, strip248From0.certified 11 (by decide +kernel)⟩

def strip248Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(265/896), (71/240)⟩, ⟨(11/64), (3/16)⟩, strip248From0.certified 12 (by decide +kernel)⟩

def strip248Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(71/240), (83/280)⟩, ⟨(1/8), (5/32)⟩, strip248From0.certified 13 (by decide +kernel)⟩

def strip248Cell14 : CountRectangle :=
  ⟨14, 4, ⟨(71/240), (199/672)⟩, ⟨(5/32), (11/64)⟩, strip248From0.certified 14 (by decide +kernel)⟩

def strip248Cell15 : CountRectangle :=
  ⟨15, 4, ⟨(71/240), (3977/13440)⟩, ⟨(11/64), (3/16)⟩, strip248From0.certified 15 (by decide +kernel)⟩

def strip248Cell16 : CountRectangle :=
  ⟨16, 4, ⟨(3977/13440), (663/2240)⟩, ⟨(11/64), (3/16)⟩, strip248From16.certified 0 (by decide +kernel)⟩

def strip248Cell17 : CountRectangle :=
  ⟨17, 4, ⟨(663/2240), (199/672)⟩, ⟨(11/64), (3/16)⟩, strip248From16.certified 1 (by decide +kernel)⟩

def strip248Cell18 : CountRectangle :=
  ⟨18, 4, ⟨(199/672), (83/280)⟩, ⟨(5/32), (11/64)⟩, strip248From16.certified 2 (by decide +kernel)⟩

def strip248Cell19 : CountRectangle :=
  ⟨19, 4, ⟨(199/672), (1991/6720)⟩, ⟨(11/64), (3/16)⟩, strip248From16.certified 3 (by decide +kernel)⟩

def strip248Cell20 : CountRectangle :=
  ⟨20, 4, ⟨(1991/6720), (83/280)⟩, ⟨(11/64), (3/16)⟩, strip248From16.certified 4 (by decide +kernel)⟩

def strip248Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(31/105), (331/1120)⟩, ⟨(-13/16), (-25/32)⟩, strip248From16.certified 5 (by decide +kernel)⟩

def strip248Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(331/1120), (71/240)⟩, ⟨(-13/16), (-25/32)⟩, strip248From16.certified 6 (by decide +kernel)⟩

def strip248Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(31/105), (71/240)⟩, ⟨(-25/32), (-3/4)⟩, strip248From16.certified 7 (by decide +kernel)⟩

def strip248Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(71/240), (199/672)⟩, ⟨(-13/16), (-25/32)⟩, strip248From16.certified 8 (by decide +kernel)⟩

def strip248Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(199/672), (83/280)⟩, ⟨(-13/16), (-25/32)⟩, strip248From16.certified 9 (by decide +kernel)⟩

def strip248Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(71/240), (83/280)⟩, ⟨(-25/32), (-3/4)⟩, strip248From16.certified 10 (by decide +kernel)⟩

def strip248Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(31/105), (83/280)⟩, ⟨(-3/4), (-1/2)⟩, strip248From16.certified 11 (by decide +kernel)⟩

def strip248Cell28 : CountRectangle :=
  ⟨28, 5, ⟨(31/105), (592508259812303/2000000000000000)⟩, ⟨(-11/16), (-5/8)⟩, strip248From16.certified 12 (by decide +kernel)⟩

def strip248Cell29 : CountRectangle :=
  ⟨29, 5, ⟨(31/105), (83/280)⟩, ⟨(-5/8), (-1/2)⟩, strip248From16.certified 13 (by decide +kernel)⟩

def strip248Cell30 : CountRectangle :=
  ⟨30, 5, ⟨(31/105), (83/280)⟩, ⟨(-1/2), (-3/8)⟩, strip248From16.certified 14 (by decide +kernel)⟩

def strip248Cell31 : CountRectangle :=
  ⟨31, 5, ⟨(31/105), (83/280)⟩, ⟨(-3/8), (-5/16)⟩, strip248From16.certified 15 (by decide +kernel)⟩

def strip248Cell32 : CountRectangle :=
  ⟨32, 5, ⟨(31/105), (83/280)⟩, ⟨(-5/16), (-1/4)⟩, strip248From32.certified 0 (by decide +kernel)⟩

def strip248Cell33 : CountRectangle :=
  ⟨33, 5, ⟨(31/105), (83/280)⟩, ⟨(-1/4), 0⟩, strip248From32.certified 1 (by decide +kernel)⟩

def strip248Cell34 : CountRectangle :=
  ⟨34, 5, ⟨(31/105), (83/280)⟩, ⟨(-1/2), 0⟩, strip248From32.certified 2 (by decide +kernel)⟩

def strip248Cell35 : CountRectangle :=
  ⟨35, 5, ⟨(31/105), (83/280)⟩, ⟨0, (1/4)⟩, strip248From32.certified 3 (by decide +kernel)⟩

def strip248Cell36 : CountRectangle :=
  ⟨36, 5, ⟨(31/105), (83/280)⟩, ⟨(1/4), (1/2)⟩, strip248From32.certified 4 (by decide +kernel)⟩

def strip248Box0 : CountCover :=
  ⟨⟨⟨(31/105), (83/280)⟩, ⟨(-166273/100000), (-77291/100000)⟩, (2461/12500), (8867/10000), (1953/4000), (74729/100000), (2461/12500), (3283/25000), (265991653126852368492087305555200116761128104633632604349537197/210584776502588381924873469528163069741207633572291200000000000), ⟨(1140374287/2500000000), (1174903383/2500000000)⟩, ⟨(-195354710201559/250000000000000), (-88140669016517/250000000000000)⟩⟩,
   [⟨⟨(31/105), (189/640)⟩, [strip248Cell0, strip248Cell1, strip248Cell2, strip248Cell3, strip248Cell4, strip248Cell21, strip248Cell23, strip248Cell27]⟩,
    ⟨⟨(189/640), (397/1344)⟩, [strip248Cell0, strip248Cell1, strip248Cell2, strip248Cell3, strip248Cell5, strip248Cell21, strip248Cell23, strip248Cell27]⟩,
    ⟨⟨(397/1344), (3971/13440)⟩, [strip248Cell0, strip248Cell1, strip248Cell2, strip248Cell3, strip248Cell6, strip248Cell21, strip248Cell23, strip248Cell27]⟩,
    ⟨⟨(3971/13440), (331/1120)⟩, [strip248Cell0, strip248Cell1, strip248Cell2, strip248Cell3, strip248Cell7, strip248Cell21, strip248Cell23, strip248Cell27]⟩,
    ⟨⟨(331/1120), (3973/13440)⟩, [strip248Cell0, strip248Cell1, strip248Cell2, strip248Cell8, strip248Cell9, strip248Cell22, strip248Cell23, strip248Cell27]⟩,
    ⟨⟨(3973/13440), (1987/6720)⟩, [strip248Cell0, strip248Cell1, strip248Cell2, strip248Cell8, strip248Cell10, strip248Cell22, strip248Cell23, strip248Cell27]⟩,
    ⟨⟨(1987/6720), (265/896)⟩, [strip248Cell0, strip248Cell1, strip248Cell2, strip248Cell8, strip248Cell11, strip248Cell22, strip248Cell23, strip248Cell27]⟩,
    ⟨⟨(265/896), (71/240)⟩, [strip248Cell0, strip248Cell1, strip248Cell2, strip248Cell8, strip248Cell12, strip248Cell22, strip248Cell23, strip248Cell27]⟩,
    ⟨⟨(71/240), (3977/13440)⟩, [strip248Cell0, strip248Cell1, strip248Cell13, strip248Cell14, strip248Cell15, strip248Cell24, strip248Cell26, strip248Cell27]⟩,
    ⟨⟨(3977/13440), (663/2240)⟩, [strip248Cell0, strip248Cell1, strip248Cell13, strip248Cell14, strip248Cell16, strip248Cell24, strip248Cell26, strip248Cell27]⟩,
    ⟨⟨(663/2240), (199/672)⟩, [strip248Cell0, strip248Cell1, strip248Cell13, strip248Cell14, strip248Cell17, strip248Cell24, strip248Cell26, strip248Cell27]⟩,
    ⟨⟨(199/672), (1991/6720)⟩, [strip248Cell0, strip248Cell1, strip248Cell13, strip248Cell18, strip248Cell19, strip248Cell25, strip248Cell26, strip248Cell27]⟩,
    ⟨⟨(1991/6720), (83/280)⟩, [strip248Cell0, strip248Cell1, strip248Cell13, strip248Cell18, strip248Cell20, strip248Cell25, strip248Cell26, strip248Cell27]⟩]⟩

theorem strip248Box0_checked : strip248Box0.check 16 = true := by decide +kernel

def strip248Box1 : CountCover :=
  ⟨⟨⟨(31/105), (83/280)⟩, ⟨(-19323/25000), (36093/100000)⟩, (4649/20000), (21601/25000), (25837/50000), (38351/50000), (4649/20000), (15757/100000), (1432692188194366133848614315051088792710795283237816840083711/1136636680815274717168740120157398534153866795919350000000000), ⟨(1140374287/2500000000), (2361603261/5000000000)⟩, ⟨(-45633259812303/125000000000000), (85237346499273/500000000000000)⟩⟩,
   [⟨⟨(31/105), (592508259812303/2000000000000000)⟩, [strip248Cell28, strip248Cell29, strip248Cell30, strip248Cell31, strip248Cell32, strip248Cell33]⟩,
    ⟨⟨(592508259812303/2000000000000000), (83/280)⟩, [strip248Cell29, strip248Cell30, strip248Cell31, strip248Cell32, strip248Cell33]⟩]⟩

theorem strip248Box1_checked : strip248Box1.check 16 = true := by decide +kernel

def strip248Box2 : CountCover :=
  ⟨⟨⟨(31/105), (83/280)⟩, ⟨(9023/25000), (148639/100000)⟩, (17587/100000), (89939/100000), (46531/100000), (18017/25000), (17587/100000), (11607/100000), (258068837309880042591869107393060478712684569345214998421024293/204071757657893229474886014458793490312346561935652800000000000), ⟨(1140374287/2500000000), (4685622141/10000000000)⟩, ⟨(10289597191601/62500000000000), (696466189416099/1000000000000000)⟩⟩,
   [⟨⟨(31/105), (83/280)⟩, [strip248Cell34, strip248Cell35, strip248Cell36]⟩]⟩

theorem strip248Box2_checked : strip248Box2.check 16 = true := by decide +kernel

def strip248Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip248Box0, strip248Box0_checked⟩,
   ⟨strip248Box1, strip248Box1_checked⟩,
   ⟨strip248Box2, strip248Box2_checked⟩]

end Sharp.Step16.CountPlacement
