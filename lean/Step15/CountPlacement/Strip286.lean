module

public import Step15.Cover.Strip286

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip286Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(143/420), (41/120)⟩, ⟨(-3/4), (-1/2)⟩, strip286From0.certified 0 (by decide +kernel)⟩

def strip286Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(143/420), (41/120)⟩, ⟨(-1/2), 0⟩, strip286From0.certified 1 (by decide +kernel)⟩

def strip286Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(143/420), (41/120)⟩, ⟨(-1/2), (-1/4)⟩, strip286From0.certified 2 (by decide +kernel)⟩

def strip286Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(143/420), (41/120)⟩, ⟨(-1/4), 0⟩, strip286From0.certified 3 (by decide +kernel)⟩

def strip286Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(143/420), (191/560)⟩, ⟨0, (1/16)⟩, strip286From0.certified 4 (by decide +kernel)⟩

def strip286Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(191/560), (41/120)⟩, ⟨0, (1/16)⟩, strip286From0.certified 5 (by decide +kernel)⟩

def strip286Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(143/420), (229/672)⟩, ⟨(1/16), (3/32)⟩, strip286From0.certified 6 (by decide +kernel)⟩

def strip286Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(229/672), (191/560)⟩, ⟨(1/16), (3/32)⟩, strip286From0.certified 7 (by decide +kernel)⟩

def strip286Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(143/420), (229/672)⟩, ⟨(3/32), (1/8)⟩, strip286From0.certified 8 (by decide +kernel)⟩

def strip286Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(229/672), (191/560)⟩, ⟨(3/32), (7/64)⟩, strip286From0.certified 9 (by decide +kernel)⟩

def strip286Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(229/672), (2291/6720)⟩, ⟨(7/64), (1/8)⟩, strip286From0.certified 10 (by decide +kernel)⟩

def strip286Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(2291/6720), (191/560)⟩, ⟨(7/64), (1/8)⟩, strip286From0.certified 11 (by decide +kernel)⟩

def strip286Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(191/560), (1147/3360)⟩, ⟨(1/16), (3/32)⟩, strip286From0.certified 12 (by decide +kernel)⟩

def strip286Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(1147/3360), (41/120)⟩, ⟨(1/16), (3/32)⟩, strip286From0.certified 13 (by decide +kernel)⟩

def strip286Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(191/560), (1147/3360)⟩, ⟨(3/32), (7/64)⟩, strip286From0.certified 14 (by decide +kernel)⟩

def strip286Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(191/560), (2293/6720)⟩, ⟨(7/64), (1/8)⟩, strip286From0.certified 15 (by decide +kernel)⟩

def strip286Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(2293/6720), (1147/3360)⟩, ⟨(7/64), (1/8)⟩, strip286From16.certified 0 (by decide +kernel)⟩

def strip286Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(1147/3360), (41/120)⟩, ⟨(3/32), (7/64)⟩, strip286From16.certified 1 (by decide +kernel)⟩

def strip286Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(1147/3360), (153/448)⟩, ⟨(7/64), (1/8)⟩, strip286From16.certified 2 (by decide +kernel)⟩

def strip286Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(153/448), (41/120)⟩, ⟨(7/64), (1/8)⟩, strip286From16.certified 3 (by decide +kernel)⟩

def strip286Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(143/420), (109/320)⟩, ⟨(1/8), (9/64)⟩, strip286From16.certified 4 (by decide +kernel)⟩

def strip286Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(109/320), (229/672)⟩, ⟨(1/8), (9/64)⟩, strip286From16.certified 5 (by decide +kernel)⟩

def strip286Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(143/420), (109/320)⟩, ⟨(9/64), (5/32)⟩, strip286From16.certified 6 (by decide +kernel)⟩

def strip286Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(109/320), (229/672)⟩, ⟨(9/64), (5/32)⟩, strip286From16.certified 7 (by decide +kernel)⟩

def strip286Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(229/672), (2291/6720)⟩, ⟨(1/8), (9/64)⟩, strip286From16.certified 8 (by decide +kernel)⟩

def strip286Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(2291/6720), (191/560)⟩, ⟨(1/8), (9/64)⟩, strip286From16.certified 9 (by decide +kernel)⟩

def strip286Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(229/672), (2291/6720)⟩, ⟨(9/64), (5/32)⟩, strip286From16.certified 10 (by decide +kernel)⟩

def strip286Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(2291/6720), (191/560)⟩, ⟨(9/64), (5/32)⟩, strip286From16.certified 11 (by decide +kernel)⟩

def strip286Cell28 : CountRectangle :=
  ⟨28, 5, ⟨(143/420), (109/320)⟩, ⟨(5/32), (11/64)⟩, strip286From16.certified 12 (by decide +kernel)⟩

def strip286Cell29 : CountRectangle :=
  ⟨29, 5, ⟨(109/320), (229/672)⟩, ⟨(5/32), (11/64)⟩, strip286From16.certified 13 (by decide +kernel)⟩

def strip286Cell30 : CountRectangle :=
  ⟨30, 6, ⟨(143/420), (229/672)⟩, ⟨(-53/64), (-13/16)⟩, strip286From16.certified 14 (by decide +kernel)⟩

def strip286Cell31 : CountRectangle :=
  ⟨31, 5, ⟨(229/672), (2291/6720)⟩, ⟨(5/32), (11/64)⟩, strip286From16.certified 15 (by decide +kernel)⟩

def strip286Cell32 : CountRectangle :=
  ⟨32, 5, ⟨(2291/6720), (191/560)⟩, ⟨(5/32), (11/64)⟩, strip286From32.certified 0 (by decide +kernel)⟩

def strip286Cell33 : CountRectangle :=
  ⟨33, 6, ⟨(229/672), (191/560)⟩, ⟨(-53/64), (-13/16)⟩, strip286From32.certified 1 (by decide +kernel)⟩

def strip286Cell34 : CountRectangle :=
  ⟨34, 5, ⟨(191/560), (2293/6720)⟩, ⟨(1/8), (9/64)⟩, strip286From32.certified 2 (by decide +kernel)⟩

def strip286Cell35 : CountRectangle :=
  ⟨35, 5, ⟨(2293/6720), (1147/3360)⟩, ⟨(1/8), (9/64)⟩, strip286From32.certified 3 (by decide +kernel)⟩

def strip286Cell36 : CountRectangle :=
  ⟨36, 5, ⟨(191/560), (2293/6720)⟩, ⟨(9/64), (5/32)⟩, strip286From32.certified 4 (by decide +kernel)⟩

def strip286Cell37 : CountRectangle :=
  ⟨37, 5, ⟨(2293/6720), (1147/3360)⟩, ⟨(9/64), (5/32)⟩, strip286From32.certified 5 (by decide +kernel)⟩

def strip286Cell38 : CountRectangle :=
  ⟨38, 5, ⟨(1147/3360), (153/448)⟩, ⟨(1/8), (9/64)⟩, strip286From32.certified 6 (by decide +kernel)⟩

def strip286Cell39 : CountRectangle :=
  ⟨39, 5, ⟨(153/448), (41/120)⟩, ⟨(1/8), (9/64)⟩, strip286From32.certified 7 (by decide +kernel)⟩

def strip286Cell40 : CountRectangle :=
  ⟨40, 5, ⟨(1147/3360), (153/448)⟩, ⟨(9/64), (5/32)⟩, strip286From32.certified 8 (by decide +kernel)⟩

def strip286Cell41 : CountRectangle :=
  ⟨41, 5, ⟨(153/448), (41/120)⟩, ⟨(9/64), (5/32)⟩, strip286From32.certified 9 (by decide +kernel)⟩

def strip286Cell42 : CountRectangle :=
  ⟨42, 5, ⟨(191/560), (2293/6720)⟩, ⟨(5/32), (11/64)⟩, strip286From32.certified 10 (by decide +kernel)⟩

def strip286Cell43 : CountRectangle :=
  ⟨43, 5, ⟨(2293/6720), (1147/3360)⟩, ⟨(5/32), (11/64)⟩, strip286From32.certified 11 (by decide +kernel)⟩

def strip286Cell44 : CountRectangle :=
  ⟨44, 6, ⟨(191/560), (1147/3360)⟩, ⟨(-53/64), (-13/16)⟩, strip286From32.certified 12 (by decide +kernel)⟩

def strip286Cell45 : CountRectangle :=
  ⟨45, 5, ⟨(1147/3360), (153/448)⟩, ⟨(5/32), (11/64)⟩, strip286From32.certified 13 (by decide +kernel)⟩

def strip286Cell46 : CountRectangle :=
  ⟨46, 5, ⟨(153/448), (41/120)⟩, ⟨(5/32), (11/64)⟩, strip286From32.certified 14 (by decide +kernel)⟩

def strip286Cell47 : CountRectangle :=
  ⟨47, 6, ⟨(1147/3360), (41/120)⟩, ⟨(-53/64), (-13/16)⟩, strip286From32.certified 15 (by decide +kernel)⟩

def strip286Cell48 : CountRectangle :=
  ⟨48, 6, ⟨(143/420), (41/120)⟩, ⟨(-13/16), (-3/4)⟩, strip286From48.certified 0 (by decide +kernel)⟩

def strip286Cell49 : CountRectangle :=
  ⟨49, 6, ⟨(143/420), (41/120)⟩, ⟨(-3/4), (-1/2)⟩, strip286From48.certified 1 (by decide +kernel)⟩

def strip286Cell50 : CountRectangle :=
  ⟨50, 5, ⟨(143/420), (41/120)⟩, ⟨0, (1/2)⟩, strip286From48.certified 2 (by decide +kernel)⟩

def strip286Cell51 : CountRectangle :=
  ⟨51, 6, ⟨(143/420), (41/120)⟩, ⟨(-1/2), 0⟩, strip286From48.certified 3 (by decide +kernel)⟩

def strip286Box0 : CountCover :=
  ⟨⟨⟨(143/420), (41/120)⟩, ⟨(-15571/10000), (-7727/10000)⟩, (3817/25000), (11227/12500), (21363/50000), (64589/100000), (3817/25000), (12151/100000), (695984180551/600000000000), ⟨(4738693429/10000000000), (1212201567/2500000000)⟩, ⟨(-18875190599757/25000000000000), (-36615884125883/100000000000000)⟩⟩,
   [⟨⟨(143/420), (41/120)⟩, [strip286Cell0, strip286Cell1]⟩]⟩

theorem strip286Box0_checked : strip286Box0.check 15 = true := by decide +kernel

def strip286Box1 : CountCover :=
  ⟨⟨⟨(143/420), (41/120)⟩, ⟨(-77271/100000), (20041/50000)⟩, (18271/100000), (549/625), (8961/20000), (66899/100000), (18271/100000), (1807/12500), (695984180551/600000000000), ⟨(4738693429/10000000000), (4869406763/10000000000)⟩, ⟨(-376263929983773/1000000000000000), (97587780937283/500000000000000)⟩⟩,
   [⟨⟨(143/420), (109/320)⟩, [strip286Cell2, strip286Cell3, strip286Cell4, strip286Cell6, strip286Cell8, strip286Cell20, strip286Cell22, strip286Cell28, strip286Cell30, strip286Cell48, strip286Cell49]⟩,
    ⟨⟨(109/320), (229/672)⟩, [strip286Cell2, strip286Cell3, strip286Cell4, strip286Cell6, strip286Cell8, strip286Cell21, strip286Cell23, strip286Cell29, strip286Cell30, strip286Cell48, strip286Cell49]⟩,
    ⟨⟨(229/672), (2291/6720)⟩, [strip286Cell2, strip286Cell3, strip286Cell4, strip286Cell7, strip286Cell9, strip286Cell10, strip286Cell24, strip286Cell26, strip286Cell31, strip286Cell33, strip286Cell48, strip286Cell49]⟩,
    ⟨⟨(2291/6720), (191/560)⟩, [strip286Cell2, strip286Cell3, strip286Cell4, strip286Cell7, strip286Cell9, strip286Cell11, strip286Cell25, strip286Cell27, strip286Cell32, strip286Cell33, strip286Cell48, strip286Cell49]⟩,
    ⟨⟨(191/560), (2293/6720)⟩, [strip286Cell2, strip286Cell3, strip286Cell5, strip286Cell12, strip286Cell14, strip286Cell15, strip286Cell34, strip286Cell36, strip286Cell42, strip286Cell44, strip286Cell48, strip286Cell49]⟩,
    ⟨⟨(2293/6720), (1147/3360)⟩, [strip286Cell2, strip286Cell3, strip286Cell5, strip286Cell12, strip286Cell14, strip286Cell16, strip286Cell35, strip286Cell37, strip286Cell43, strip286Cell44, strip286Cell48, strip286Cell49]⟩,
    ⟨⟨(1147/3360), (153/448)⟩, [strip286Cell2, strip286Cell3, strip286Cell5, strip286Cell13, strip286Cell17, strip286Cell18, strip286Cell38, strip286Cell40, strip286Cell45, strip286Cell47, strip286Cell48, strip286Cell49]⟩,
    ⟨⟨(153/448), (41/120)⟩, [strip286Cell2, strip286Cell3, strip286Cell5, strip286Cell13, strip286Cell17, strip286Cell19, strip286Cell39, strip286Cell41, strip286Cell46, strip286Cell47, strip286Cell48, strip286Cell49]⟩]⟩

theorem strip286Box1_checked : strip286Box1.check 15 = true := by decide +kernel

def strip286Box2 : CountCover :=
  ⟨⟨⟨(143/420), (41/120)⟩, ⟨(40081/100000), (58669/50000)⟩, (5349/50000), (116/125), (4733/12500), (19/32), (5349/50000), (8621/100000), (695984180551/600000000000), ⟨(4738693429/10000000000), (2408643579/5000000000)⟩, ⟨(189931571327749/1000000000000000), (141312710136351/250000000000000)⟩⟩,
   [⟨⟨(143/420), (41/120)⟩, [strip286Cell50, strip286Cell51]⟩]⟩

theorem strip286Box2_checked : strip286Box2.check 15 = true := by decide +kernel

def strip286Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip286Box0, strip286Box0_checked⟩,
   ⟨strip286Box1, strip286Box1_checked⟩,
   ⟨strip286Box2, strip286Box2_checked⟩]

end Sharp.Step15.CountPlacement
