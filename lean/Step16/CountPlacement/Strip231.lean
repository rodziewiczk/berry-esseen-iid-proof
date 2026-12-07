module

public import Step16.Cover.Strip231

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip231Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(11/40), (29/105)⟩, ⟨(-1/2), (-3/8)⟩, strip231From0.certified 0 (by decide +kernel)⟩

def strip231Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(11/40), (29/105)⟩, ⟨(-3/8), (-5/16)⟩, strip231From0.certified 1 (by decide +kernel)⟩

def strip231Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(11/40), (29/105)⟩, ⟨(-5/16), (-1/4)⟩, strip231From0.certified 2 (by decide +kernel)⟩

def strip231Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(11/40), (29/105)⟩, ⟨(-1/4), 0⟩, strip231From0.certified 3 (by decide +kernel)⟩

def strip231Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(11/40), (29/105)⟩, ⟨0, (1/16)⟩, strip231From0.certified 4 (by decide +kernel)⟩

def strip231Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(11/40), (29/105)⟩, ⟨0, (1/4)⟩, strip231From0.certified 5 (by decide +kernel)⟩

def strip231Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(11/40), (29/105)⟩, ⟨(1/4), (1/2)⟩, strip231From0.certified 6 (by decide +kernel)⟩

def strip231Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(11/40), (29/105)⟩, ⟨(-1/2), 0⟩, strip231From0.certified 7 (by decide +kernel)⟩

def strip231Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(11/40), (29/105)⟩, ⟨0, (1/8)⟩, strip231From0.certified 8 (by decide +kernel)⟩

def strip231Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(11/40), (463/1680)⟩, ⟨(1/8), (5/32)⟩, strip231From0.certified 9 (by decide +kernel)⟩

def strip231Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(11/40), (185/672)⟩, ⟨(5/32), (11/64)⟩, strip231From0.certified 10 (by decide +kernel)⟩

def strip231Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(11/40), (1849/6720)⟩, ⟨(11/64), (3/16)⟩, strip231From0.certified 11 (by decide +kernel)⟩

def strip231Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(1849/6720), (185/672)⟩, ⟨(11/64), (3/16)⟩, strip231From0.certified 12 (by decide +kernel)⟩

def strip231Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(185/672), (463/1680)⟩, ⟨(5/32), (11/64)⟩, strip231From0.certified 13 (by decide +kernel)⟩

def strip231Cell14 : CountRectangle :=
  ⟨14, 4, ⟨(185/672), (617/2240)⟩, ⟨(11/64), (3/16)⟩, strip231From0.certified 14 (by decide +kernel)⟩

def strip231Cell15 : CountRectangle :=
  ⟨15, 4, ⟨(617/2240), (463/1680)⟩, ⟨(11/64), (3/16)⟩, strip231From0.certified 15 (by decide +kernel)⟩

def strip231Cell16 : CountRectangle :=
  ⟨16, 4, ⟨(463/1680), (29/105)⟩, ⟨(1/8), (5/32)⟩, strip231From16.certified 0 (by decide +kernel)⟩

def strip231Cell17 : CountRectangle :=
  ⟨17, 4, ⟨(463/1680), (309/1120)⟩, ⟨(5/32), (11/64)⟩, strip231From16.certified 1 (by decide +kernel)⟩

def strip231Cell18 : CountRectangle :=
  ⟨18, 4, ⟨(463/1680), (1853/6720)⟩, ⟨(11/64), (3/16)⟩, strip231From16.certified 2 (by decide +kernel)⟩

def strip231Cell19 : CountRectangle :=
  ⟨19, 4, ⟨(1853/6720), (309/1120)⟩, ⟨(11/64), (3/16)⟩, strip231From16.certified 3 (by decide +kernel)⟩

def strip231Cell20 : CountRectangle :=
  ⟨20, 4, ⟨(309/1120), (29/105)⟩, ⟨(5/32), (11/64)⟩, strip231From16.certified 4 (by decide +kernel)⟩

def strip231Cell21 : CountRectangle :=
  ⟨21, 4, ⟨(309/1120), (53/192)⟩, ⟨(11/64), (3/16)⟩, strip231From16.certified 5 (by decide +kernel)⟩

def strip231Cell22 : CountRectangle :=
  ⟨22, 4, ⟨(53/192), (29/105)⟩, ⟨(11/64), (3/16)⟩, strip231From16.certified 6 (by decide +kernel)⟩

def strip231Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(11/40), (1849/6720)⟩, ⟨(-13/16), (-51/64)⟩, strip231From16.certified 7 (by decide +kernel)⟩

def strip231Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(1849/6720), (185/672)⟩, ⟨(-13/16), (-51/64)⟩, strip231From16.certified 8 (by decide +kernel)⟩

def strip231Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(11/40), (185/672)⟩, ⟨(-51/64), (-25/32)⟩, strip231From16.certified 9 (by decide +kernel)⟩

def strip231Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(185/672), (617/2240)⟩, ⟨(-13/16), (-51/64)⟩, strip231From16.certified 10 (by decide +kernel)⟩

def strip231Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(617/2240), (463/1680)⟩, ⟨(-13/16), (-51/64)⟩, strip231From16.certified 11 (by decide +kernel)⟩

def strip231Cell28 : CountRectangle :=
  ⟨28, 5, ⟨(185/672), (463/1680)⟩, ⟨(-51/64), (-25/32)⟩, strip231From16.certified 12 (by decide +kernel)⟩

def strip231Cell29 : CountRectangle :=
  ⟨29, 5, ⟨(11/40), (463/1680)⟩, ⟨(-25/32), (-3/4)⟩, strip231From16.certified 13 (by decide +kernel)⟩

def strip231Cell30 : CountRectangle :=
  ⟨30, 5, ⟨(463/1680), (1853/6720)⟩, ⟨(-13/16), (-51/64)⟩, strip231From16.certified 14 (by decide +kernel)⟩

def strip231Cell31 : CountRectangle :=
  ⟨31, 5, ⟨(1853/6720), (309/1120)⟩, ⟨(-13/16), (-51/64)⟩, strip231From16.certified 15 (by decide +kernel)⟩

def strip231Cell32 : CountRectangle :=
  ⟨32, 5, ⟨(463/1680), (309/1120)⟩, ⟨(-51/64), (-25/32)⟩, strip231From32.certified 0 (by decide +kernel)⟩

def strip231Cell33 : CountRectangle :=
  ⟨33, 5, ⟨(309/1120), (53/192)⟩, ⟨(-13/16), (-51/64)⟩, strip231From32.certified 1 (by decide +kernel)⟩

def strip231Cell34 : CountRectangle :=
  ⟨34, 5, ⟨(53/192), (1237/4480)⟩, ⟨(-13/16), (-51/64)⟩, strip231From32.certified 2 (by decide +kernel)⟩

def strip231Cell35 : CountRectangle :=
  ⟨35, 5, ⟨(1237/4480), (29/105)⟩, ⟨(-13/16), (-51/64)⟩, strip231From32.certified 3 (by decide +kernel)⟩

def strip231Cell36 : CountRectangle :=
  ⟨36, 5, ⟨(309/1120), (29/105)⟩, ⟨(-51/64), (-25/32)⟩, strip231From32.certified 4 (by decide +kernel)⟩

def strip231Cell37 : CountRectangle :=
  ⟨37, 5, ⟨(463/1680), (29/105)⟩, ⟨(-25/32), (-3/4)⟩, strip231From32.certified 5 (by decide +kernel)⟩

def strip231Cell38 : CountRectangle :=
  ⟨38, 5, ⟨(11/40), (29/105)⟩, ⟨(-3/4), (-1/2)⟩, strip231From32.certified 6 (by decide +kernel)⟩

def strip231Cell39 : CountRectangle :=
  ⟨39, 5, ⟨(11/40), (29/105)⟩, ⟨(-1/2), 0⟩, strip231From32.certified 7 (by decide +kernel)⟩

def strip231Cell40 : CountRectangle :=
  ⟨40, 5, ⟨(11/40), (29/105)⟩, ⟨(-1/2), (-1/4)⟩, strip231From32.certified 8 (by decide +kernel)⟩

def strip231Cell41 : CountRectangle :=
  ⟨41, 5, ⟨(11/40), (29/105)⟩, ⟨(-1/4), 0⟩, strip231From32.certified 9 (by decide +kernel)⟩

def strip231Cell42 : CountRectangle :=
  ⟨42, 5, ⟨(11/40), (29/105)⟩, ⟨0, (1/2)⟩, strip231From32.certified 10 (by decide +kernel)⟩

def strip231Box0 : CountCover :=
  ⟨⟨⟨(11/40), (29/105)⟩, ⟨(-34473/20000), (-80313/100000)⟩, (12071/50000), (43189/50000), (11207/20000), (20859/25000), (12071/50000), (2997/20000), (9083107462285568512552583099076191274731197396231/6930614534103746905897356446651380654525000000000), ⟨(2232571387/5000000000), (4636788189/10000000000)⟩, ⟨(-159843999239397/200000000000000), (-179304505804131/500000000000000)⟩⟩,
   [⟨⟨(11/40), (29/105)⟩, [strip231Cell0, strip231Cell1, strip231Cell2, strip231Cell3, strip231Cell4]⟩]⟩

theorem strip231Box0_checked : strip231Box0.check 16 = true := by decide +kernel

def strip231Box1 : CountCover :=
  ⟨⟨⟨(11/40), (29/105)⟩, ⟨(-40157/50000), (17039/50000)⟩, (15459/100000), (2853/3125), (8439/20000), (67147/100000), (15459/100000), (4797/50000), (932853294279538991332142804162633383167308105380312696129861/702877245258999263686166308602152538410854086968400000000000), ⟨(2232571387/5000000000), (572236801/1250000000)⟩, ⟨(-22979313217757/62500000000000), (9750342852239/62500000000000)⟩⟩,
   [⟨⟨(11/40), (29/105)⟩, [strip231Cell5, strip231Cell6, strip231Cell7]⟩]⟩

theorem strip231Box1_checked : strip231Box1.check 16 = true := by decide +kernel

def strip231Box2 : CountCover :=
  ⟨⟨⟨(11/40), (29/105)⟩, ⟨(-40157/50000), (17039/50000)⟩, (5283/25000), (11023/12500), (24893/50000), (7493/10000), (5283/25000), (1619/12500), (156426241234266845831674119593828037279461596873641761548040483/118822484387033358024381017582626819650459626545747700000000000), ⟨(2232571387/5000000000), (923291497/2000000000)⟩, ⟨(-37076616645029/100000000000000), (15731963817383/100000000000000)⟩⟩,
   [⟨⟨(11/40), (1849/6720)⟩, [strip231Cell8, strip231Cell9, strip231Cell10, strip231Cell11, strip231Cell23, strip231Cell25, strip231Cell29, strip231Cell38, strip231Cell39]⟩,
    ⟨⟨(1849/6720), (185/672)⟩, [strip231Cell8, strip231Cell9, strip231Cell10, strip231Cell12, strip231Cell24, strip231Cell25, strip231Cell29, strip231Cell38, strip231Cell39]⟩,
    ⟨⟨(185/672), (617/2240)⟩, [strip231Cell8, strip231Cell9, strip231Cell13, strip231Cell14, strip231Cell26, strip231Cell28, strip231Cell29, strip231Cell38, strip231Cell39]⟩,
    ⟨⟨(617/2240), (463/1680)⟩, [strip231Cell8, strip231Cell9, strip231Cell13, strip231Cell15, strip231Cell27, strip231Cell28, strip231Cell29, strip231Cell38, strip231Cell39]⟩,
    ⟨⟨(463/1680), (1853/6720)⟩, [strip231Cell8, strip231Cell16, strip231Cell17, strip231Cell18, strip231Cell30, strip231Cell32, strip231Cell37, strip231Cell38, strip231Cell39]⟩,
    ⟨⟨(1853/6720), (309/1120)⟩, [strip231Cell8, strip231Cell16, strip231Cell17, strip231Cell19, strip231Cell31, strip231Cell32, strip231Cell37, strip231Cell38, strip231Cell39]⟩,
    ⟨⟨(309/1120), (53/192)⟩, [strip231Cell8, strip231Cell16, strip231Cell20, strip231Cell21, strip231Cell33, strip231Cell36, strip231Cell37, strip231Cell38, strip231Cell39]⟩,
    ⟨⟨(53/192), (1237/4480)⟩, [strip231Cell8, strip231Cell16, strip231Cell20, strip231Cell22, strip231Cell34, strip231Cell36, strip231Cell37, strip231Cell38, strip231Cell39]⟩,
    ⟨⟨(1237/4480), (29/105)⟩, [strip231Cell8, strip231Cell16, strip231Cell20, strip231Cell22, strip231Cell35, strip231Cell36, strip231Cell37, strip231Cell38, strip231Cell39]⟩]⟩

theorem strip231Box2_checked : strip231Box2.check 16 = true := by decide +kernel

def strip231Box3 : CountCover :=
  ⟨⟨⟨(11/40), (29/105)⟩, ⟨(34077/100000), (37117/25000)⟩, (26569/100000), (10597/12500), (58537/100000), (1713/2000), (26569/100000), (8369/50000), (58392843276405756759099982450505758603981862383749/44665596121429336682945739861156850896537500000000), ⟨(2232571387/5000000000), (2326558199/5000000000)⟩, ⟨(76079335154799/500000000000000), (86354860672283/125000000000000)⟩⟩,
   [⟨⟨(11/40), (29/105)⟩, [strip231Cell40, strip231Cell41, strip231Cell42]⟩]⟩

theorem strip231Box3_checked : strip231Box3.check 16 = true := by decide +kernel

def strip231Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip231Box0, strip231Box0_checked⟩,
   ⟨strip231Box1, strip231Box1_checked⟩,
   ⟨strip231Box2, strip231Box2_checked⟩,
   ⟨strip231Box3, strip231Box3_checked⟩]

end Sharp.Step16.CountPlacement
