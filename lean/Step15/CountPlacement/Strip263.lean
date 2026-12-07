module

public import Step15.Cover.Strip263

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip263Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(263/840), (11/35)⟩, ⟨(-1/2), 0⟩, strip263From0.certified 0 (by decide +kernel)⟩

def strip263Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(263/840), (11/35)⟩, ⟨0, (1/16)⟩, strip263From0.certified 1 (by decide +kernel)⟩

def strip263Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(263/840), (527/1680)⟩, ⟨(1/16), (1/8)⟩, strip263From0.certified 2 (by decide +kernel)⟩

def strip263Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(527/1680), (11/35)⟩, ⟨(1/16), (1/8)⟩, strip263From0.certified 3 (by decide +kernel)⟩

def strip263Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(263/840), (527/1680)⟩, ⟨(1/8), (3/16)⟩, strip263From0.certified 4 (by decide +kernel)⟩

def strip263Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(527/1680), (11/35)⟩, ⟨(1/8), (3/16)⟩, strip263From0.certified 5 (by decide +kernel)⟩

def strip263Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(263/840), (11/35)⟩, ⟨(-13/16), (-3/4)⟩, strip263From0.certified 6 (by decide +kernel)⟩

def strip263Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(263/840), (11/35)⟩, ⟨(-3/4), (-1/2)⟩, strip263From0.certified 7 (by decide +kernel)⟩

def strip263Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(263/840), (11/35)⟩, ⟨(-1/2), 0⟩, strip263From0.certified 8 (by decide +kernel)⟩

def strip263Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(263/840), (11/35)⟩, ⟨0, (1/16)⟩, strip263From0.certified 9 (by decide +kernel)⟩

def strip263Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(263/840), (527/1680)⟩, ⟨(1/16), (1/8)⟩, strip263From0.certified 10 (by decide +kernel)⟩

def strip263Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(527/1680), (11/35)⟩, ⟨(1/16), (1/8)⟩, strip263From0.certified 11 (by decide +kernel)⟩

def strip263Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(263/840), (527/1680)⟩, ⟨(1/8), (3/16)⟩, strip263From0.certified 12 (by decide +kernel)⟩

def strip263Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(527/1680), (11/35)⟩, ⟨(1/8), (3/16)⟩, strip263From0.certified 13 (by decide +kernel)⟩

def strip263Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(263/840), (11/35)⟩, ⟨(-13/16), (-3/4)⟩, strip263From0.certified 14 (by decide +kernel)⟩

def strip263Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(263/840), (11/35)⟩, ⟨(-3/4), (-1/2)⟩, strip263From0.certified 15 (by decide +kernel)⟩

def strip263Cell16 : CountRectangle :=
  ⟨16, 4, ⟨(263/840), (11/35)⟩, ⟨(-1/2), 0⟩, strip263From16.certified 0 (by decide +kernel)⟩

def strip263Cell17 : CountRectangle :=
  ⟨17, 4, ⟨(263/840), (11/35)⟩, ⟨0, (1/4)⟩, strip263From16.certified 1 (by decide +kernel)⟩

def strip263Cell18 : CountRectangle :=
  ⟨18, 4, ⟨(263/840), (11/35)⟩, ⟨(1/4), (1/2)⟩, strip263From16.certified 2 (by decide +kernel)⟩

def strip263Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(263/840), (527/1680)⟩, ⟨(-11/16), (-5/8)⟩, strip263From16.certified 3 (by decide +kernel)⟩

def strip263Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(527/1680), (11/35)⟩, ⟨(-11/16), (-5/8)⟩, strip263From16.certified 4 (by decide +kernel)⟩

def strip263Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(263/840), (11/35)⟩, ⟨(-5/8), (-1/2)⟩, strip263From16.certified 5 (by decide +kernel)⟩

def strip263Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(263/840), (11/35)⟩, ⟨(-1/2), (-3/8)⟩, strip263From16.certified 6 (by decide +kernel)⟩

def strip263Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(263/840), (527/1680)⟩, ⟨(-3/8), (-5/16)⟩, strip263From16.certified 7 (by decide +kernel)⟩

def strip263Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(527/1680), (11/35)⟩, ⟨(-3/8), (-5/16)⟩, strip263From16.certified 8 (by decide +kernel)⟩

def strip263Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(263/840), (351/1120)⟩, ⟨(-5/16), (-9/32)⟩, strip263From16.certified 9 (by decide +kernel)⟩

def strip263Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(351/1120), (527/1680)⟩, ⟨(-5/16), (-9/32)⟩, strip263From16.certified 10 (by decide +kernel)⟩

def strip263Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(263/840), (351/1120)⟩, ⟨(-9/32), (-17/64)⟩, strip263From16.certified 11 (by decide +kernel)⟩

def strip263Cell28 : CountRectangle :=
  ⟨28, 5, ⟨(263/840), (351/1120)⟩, ⟨(-17/64), (-1/4)⟩, strip263From16.certified 12 (by decide +kernel)⟩

def strip263Cell29 : CountRectangle :=
  ⟨29, 5, ⟨(351/1120), (527/1680)⟩, ⟨(-9/32), (-17/64)⟩, strip263From16.certified 13 (by decide +kernel)⟩

def strip263Cell30 : CountRectangle :=
  ⟨30, 5, ⟨(351/1120), (527/1680)⟩, ⟨(-17/64), (-1/4)⟩, strip263From16.certified 14 (by decide +kernel)⟩

def strip263Cell31 : CountRectangle :=
  ⟨31, 5, ⟨(527/1680), (211/672)⟩, ⟨(-5/16), (-9/32)⟩, strip263From16.certified 15 (by decide +kernel)⟩

def strip263Cell32 : CountRectangle :=
  ⟨32, 5, ⟨(211/672), (11/35)⟩, ⟨(-5/16), (-9/32)⟩, strip263From32.certified 0 (by decide +kernel)⟩

def strip263Cell33 : CountRectangle :=
  ⟨33, 5, ⟨(527/1680), (703/2240)⟩, ⟨(-9/32), (-17/64)⟩, strip263From32.certified 1 (by decide +kernel)⟩

def strip263Cell34 : CountRectangle :=
  ⟨34, 5, ⟨(703/2240), (211/672)⟩, ⟨(-9/32), (-17/64)⟩, strip263From32.certified 2 (by decide +kernel)⟩

def strip263Cell35 : CountRectangle :=
  ⟨35, 5, ⟨(527/1680), (211/672)⟩, ⟨(-17/64), (-1/4)⟩, strip263From32.certified 3 (by decide +kernel)⟩

def strip263Cell36 : CountRectangle :=
  ⟨36, 5, ⟨(211/672), (2111/6720)⟩, ⟨(-9/32), (-17/64)⟩, strip263From32.certified 4 (by decide +kernel)⟩

def strip263Cell37 : CountRectangle :=
  ⟨37, 5, ⟨(2111/6720), (11/35)⟩, ⟨(-9/32), (-17/64)⟩, strip263From32.certified 5 (by decide +kernel)⟩

def strip263Cell38 : CountRectangle :=
  ⟨38, 5, ⟨(211/672), (11/35)⟩, ⟨(-17/64), (-1/4)⟩, strip263From32.certified 6 (by decide +kernel)⟩

def strip263Cell39 : CountRectangle :=
  ⟨39, 5, ⟨(263/840), (527/1680)⟩, ⟨(-1/4), (-3/16)⟩, strip263From32.certified 7 (by decide +kernel)⟩

def strip263Cell40 : CountRectangle :=
  ⟨40, 5, ⟨(527/1680), (11/35)⟩, ⟨(-1/4), (-3/16)⟩, strip263From32.certified 8 (by decide +kernel)⟩

def strip263Cell41 : CountRectangle :=
  ⟨41, 5, ⟨(263/840), (11/35)⟩, ⟨(-3/16), (-1/8)⟩, strip263From32.certified 9 (by decide +kernel)⟩

def strip263Cell42 : CountRectangle :=
  ⟨42, 5, ⟨(263/840), (11/35)⟩, ⟨(-1/8), 0⟩, strip263From32.certified 10 (by decide +kernel)⟩

def strip263Cell43 : CountRectangle :=
  ⟨43, 5, ⟨(263/840), (11/35)⟩, ⟨(-1/4), 0⟩, strip263From32.certified 11 (by decide +kernel)⟩

def strip263Cell44 : CountRectangle :=
  ⟨44, 5, ⟨(263/840), (11/35)⟩, ⟨0, (1/4)⟩, strip263From32.certified 12 (by decide +kernel)⟩

def strip263Cell45 : CountRectangle :=
  ⟨45, 5, ⟨(263/840), (11/35)⟩, ⟨(1/4), (1/2)⟩, strip263From32.certified 13 (by decide +kernel)⟩

def strip263Box0 : CountCover :=
  ⟨⟨⟨(263/840), (11/35)⟩, ⟨(-82479/50000), (-3111/4000)⟩, (17353/100000), (88943/100000), (2931/6250), (17981/25000), (17353/100000), (161/1250), (27803268009928390842089116499087613098913291490048055121547/22691191900976044861014307984627360195970482039160937500000), ⟨(927505493/2000000000), (4765279329/10000000000)⟩, ⟨(-393035473776591/500000000000000), (-2885469588723/8000000000000)⟩⟩,
   [⟨⟨(263/840), (527/1680)⟩, [strip263Cell0, strip263Cell1, strip263Cell2, strip263Cell4, strip263Cell6, strip263Cell7]⟩,
    ⟨⟨(527/1680), (11/35)⟩, [strip263Cell0, strip263Cell1, strip263Cell3, strip263Cell5, strip263Cell6, strip263Cell7]⟩]⟩

theorem strip263Box0_checked : strip263Box0.check 15 = true := by decide +kernel

def strip263Box1 : CountCover :=
  ⟨⟨⟨(263/840), (11/35)⟩, ⟨(-79531/50000), (-3111/4000)⟩, (16273/100000), (22429/25000), (45289/100000), (17479/25000), (16273/100000), (5797/50000), (94303041603237796161212477629833118488914183863098897106933/77172821921696528115538421980099502463043704651022656250000), ⟨(927505493/2000000000), (1189429671/2500000000)⟩, ⟨(-94596531164301/125000000000000), (-2885469588723/8000000000000)⟩⟩,
   [⟨⟨(263/840), (527/1680)⟩, [strip263Cell8, strip263Cell9, strip263Cell10, strip263Cell12, strip263Cell14, strip263Cell15]⟩,
    ⟨⟨(527/1680), (11/35)⟩, [strip263Cell8, strip263Cell9, strip263Cell11, strip263Cell13, strip263Cell14, strip263Cell15]⟩]⟩

theorem strip263Box1_checked : strip263Box1.check 15 = true := by decide +kernel

def strip263Box2 : CountCover :=
  ⟨⟨⟨(263/840), (11/35)⟩, ⟨(-10223/6250), (-3111/4000)⟩, (1563/10000), (90109/100000), (2811/6250), (69749/100000), (1563/10000), (5747/50000), (12961/9600), ⟨(927505493/2000000000), (4753211589/10000000000)⟩, ⟨(-48592082074347/62500000000000), (-2885469588723/8000000000000)⟩⟩,
   [⟨⟨(263/840), (11/35)⟩, [strip263Cell16, strip263Cell17, strip263Cell18]⟩]⟩

theorem strip263Box2_checked : strip263Box2.check 15 = true := by decide +kernel

def strip263Box3 : CountCover :=
  ⟨⟨⟨(263/840), (11/35)⟩, ⟨(-4861/6250), (7949/20000)⟩, (24677/100000), (84193/100000), (26553/50000), (77861/100000), (24677/100000), (3567/20000), (3080278435952960141979578428063108659048163777030389226459513592453/2531475501928013579489412748923343198257809226583798613046484375000), ⟨(927505493/2000000000), (4816238547/10000000000)⟩, ⟨(-23411735576967/62500000000000), (38284280210103/200000000000000)⟩⟩,
   [⟨⟨(263/840), (351/1120)⟩, [strip263Cell19, strip263Cell21, strip263Cell22, strip263Cell23, strip263Cell25, strip263Cell27, strip263Cell28, strip263Cell39, strip263Cell41, strip263Cell42]⟩,
    ⟨⟨(351/1120), (527/1680)⟩, [strip263Cell19, strip263Cell21, strip263Cell22, strip263Cell23, strip263Cell26, strip263Cell29, strip263Cell30, strip263Cell39, strip263Cell41, strip263Cell42]⟩,
    ⟨⟨(527/1680), (703/2240)⟩, [strip263Cell20, strip263Cell21, strip263Cell22, strip263Cell24, strip263Cell31, strip263Cell33, strip263Cell35, strip263Cell40, strip263Cell41, strip263Cell42]⟩,
    ⟨⟨(703/2240), (211/672)⟩, [strip263Cell20, strip263Cell21, strip263Cell22, strip263Cell24, strip263Cell31, strip263Cell34, strip263Cell35, strip263Cell40, strip263Cell41, strip263Cell42]⟩,
    ⟨⟨(211/672), (2111/6720)⟩, [strip263Cell20, strip263Cell21, strip263Cell22, strip263Cell24, strip263Cell32, strip263Cell36, strip263Cell38, strip263Cell40, strip263Cell41, strip263Cell42]⟩,
    ⟨⟨(2111/6720), (11/35)⟩, [strip263Cell20, strip263Cell21, strip263Cell22, strip263Cell24, strip263Cell32, strip263Cell37, strip263Cell38, strip263Cell40, strip263Cell41, strip263Cell42]⟩]⟩

theorem strip263Box3_checked : strip263Box3.check 15 = true := by decide +kernel

def strip263Box4 : CountCover :=
  ⟨⟨⟨(263/840), (11/35)⟩, ⟨(1242/3125), (31453/20000)⟩, (1313/6250), (43273/50000), (50219/100000), (37779/50000), (1313/6250), (3777/25000), (1633532656243089587060093274564715344181199769438122275718657/1340722119223454089722578789655118904334721598389828906250000), ⟨(927505493/2000000000), (479077799/1000000000)⟩, ⟨(575980911153/3125000000000), (15068434011947/20000000000000)⟩⟩,
   [⟨⟨(263/840), (11/35)⟩, [strip263Cell43, strip263Cell44, strip263Cell45]⟩]⟩

theorem strip263Box4_checked : strip263Box4.check 15 = true := by decide +kernel

def strip263Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip263Box0, strip263Box0_checked⟩,
   ⟨strip263Box1, strip263Box1_checked⟩,
   ⟨strip263Box2, strip263Box2_checked⟩,
   ⟨strip263Box3, strip263Box3_checked⟩,
   ⟨strip263Box4, strip263Box4_checked⟩]

end Sharp.Step15.CountPlacement
