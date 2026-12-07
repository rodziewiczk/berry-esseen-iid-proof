module

public import Step15.Cover.Strip289

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip289Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(289/840), (29/84)⟩, ⟨(1/4), (1/2)⟩, strip289From0.certified 0 (by decide +kernel)⟩

def strip289Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(289/840), (29/84)⟩, ⟨(-1/2), 0⟩, strip289From0.certified 1 (by decide +kernel)⟩

def strip289Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(289/840), (29/84)⟩, ⟨(-1/2), 0⟩, strip289From0.certified 2 (by decide +kernel)⟩

def strip289Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(289/840), (29/84)⟩, ⟨0, (1/8)⟩, strip289From0.certified 3 (by decide +kernel)⟩

def strip289Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(289/840), (193/560)⟩, ⟨(1/8), (3/16)⟩, strip289From0.certified 4 (by decide +kernel)⟩

def strip289Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(193/560), (29/84)⟩, ⟨(1/8), (3/16)⟩, strip289From0.certified 5 (by decide +kernel)⟩

def strip289Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(289/840), (29/84)⟩, ⟨(3/16), (1/4)⟩, strip289From0.certified 6 (by decide +kernel)⟩

def strip289Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(289/840), (29/84)⟩, ⟨(1/4), (1/2)⟩, strip289From0.certified 7 (by decide +kernel)⟩

def strip289Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(289/840), (29/84)⟩, ⟨(-1/2), 0⟩, strip289From0.certified 8 (by decide +kernel)⟩

def strip289Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(289/840), (29/84)⟩, ⟨0, (1/8)⟩, strip289From0.certified 9 (by decide +kernel)⟩

def strip289Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(289/840), (193/560)⟩, ⟨(1/8), (5/32)⟩, strip289From0.certified 10 (by decide +kernel)⟩

def strip289Cell11 : CountRectangle :=
  ⟨11, 6, ⟨(289/840), (193/560)⟩, ⟨(-27/32), (-13/16)⟩, strip289From0.certified 11 (by decide +kernel)⟩

def strip289Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(193/560), (29/84)⟩, ⟨(1/8), (5/32)⟩, strip289From0.certified 12 (by decide +kernel)⟩

def strip289Cell13 : CountRectangle :=
  ⟨13, 6, ⟨(193/560), (29/84)⟩, ⟨(-27/32), (-13/16)⟩, strip289From0.certified 13 (by decide +kernel)⟩

def strip289Cell14 : CountRectangle :=
  ⟨14, 6, ⟨(289/840), (29/84)⟩, ⟨(-13/16), (-3/4)⟩, strip289From0.certified 14 (by decide +kernel)⟩

def strip289Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(289/840), (29/84)⟩, ⟨(1/4), (1/2)⟩, strip289From0.certified 15 (by decide +kernel)⟩

def strip289Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(289/840), (29/84)⟩, ⟨0, (1/2)⟩, strip289From16.certified 0 (by decide +kernel)⟩

def strip289Cell17 : CountRectangle :=
  ⟨17, 6, ⟨(289/840), (29/84)⟩, ⟨(-1/2), 0⟩, strip289From16.certified 1 (by decide +kernel)⟩

def strip289Box0 : CountCover :=
  ⟨⟨⟨(289/840), (29/84)⟩, ⟨(-154407/100000), (-7727/10000)⟩, (3553/25000), (18091/20000), (41529/100000), (6287/10000), (3553/25000), (11483/100000), (242003426219/210000000000), ⟨(4750566859/10000000000), (970615103/2000000000)⟩, ⟨(-149869766208921/200000000000000), (-36707630119493/100000000000000)⟩⟩,
   [⟨⟨(289/840), (29/84)⟩, [strip289Cell0, strip289Cell1]⟩]⟩

theorem strip289Box0_checked : strip289Box0.check 15 = true := by decide +kernel

def strip289Box1 : CountCover :=
  ⟨⟨⟨(289/840), (29/84)⟩, ⟨(-77271/100000), (20041/50000)⟩, (15161/100000), (44871/50000), (41999/100000), (63681/100000), (15161/100000), (12663/100000), (242003426219/210000000000), ⟨(4750566859/10000000000), (4859589347/10000000000)⟩, ⟨(-375505328432037/1000000000000000), (97391030103227/500000000000000)⟩⟩,
   [⟨⟨(289/840), (193/560)⟩, [strip289Cell2, strip289Cell3, strip289Cell4, strip289Cell6, strip289Cell7]⟩,
    ⟨⟨(193/560), (29/84)⟩, [strip289Cell2, strip289Cell3, strip289Cell5, strip289Cell6, strip289Cell7]⟩]⟩

theorem strip289Box1_checked : strip289Box1.check 15 = true := by decide +kernel

def strip289Box2 : CountCover :=
  ⟨⟨⟨(289/840), (29/84)⟩, ⟨(-77271/100000), (20041/50000)⟩, (15799/100000), (5587/6250), (42281/100000), (63781/100000), (15799/100000), (12689/100000), (242003426219/210000000000), ⟨(4750566859/10000000000), (972792721/2000000000)⟩, ⟨(-75168666344391/200000000000000), (19495738921561/100000000000000)⟩⟩,
   [⟨⟨(289/840), (193/560)⟩, [strip289Cell8, strip289Cell9, strip289Cell10, strip289Cell11, strip289Cell14, strip289Cell15]⟩,
    ⟨⟨(193/560), (29/84)⟩, [strip289Cell8, strip289Cell9, strip289Cell12, strip289Cell13, strip289Cell14, strip289Cell15]⟩]⟩

theorem strip289Box2_checked : strip289Box2.check 15 = true := by decide +kernel

def strip289Box3 : CountCover :=
  ⟨⟨⟨(289/840), (29/84)⟩, ⟨(40081/100000), (28743/25000)⟩, (10193/100000), (2327/2500), (18599/50000), (5831/10000), (10193/100000), (1667/20000), (242003426219/210000000000), ⟨(4750566859/10000000000), (4825392069/10000000000)⟩, ⟨(190407470275579/1000000000000000), (138696244239267/250000000000000)⟩⟩,
   [⟨⟨(289/840), (29/84)⟩, [strip289Cell16, strip289Cell17]⟩]⟩

theorem strip289Box3_checked : strip289Box3.check 15 = true := by decide +kernel

def strip289Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip289Box0, strip289Box0_checked⟩,
   ⟨strip289Box1, strip289Box1_checked⟩,
   ⟨strip289Box2, strip289Box2_checked⟩,
   ⟨strip289Box3, strip289Box3_checked⟩]

end Sharp.Step15.CountPlacement
