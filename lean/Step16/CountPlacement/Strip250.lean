module

public import Step16.Cover.Strip250

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip250Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(25/84), (2388449184203899/8000000000000000)⟩, ⟨(-1/2), 0⟩, strip250From0.certified 0 (by decide +kernel)⟩

def strip250Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(25/84), (251/840)⟩, ⟨0, (1/8)⟩, strip250From0.certified 1 (by decide +kernel)⟩

def strip250Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(25/84), (167/560)⟩, ⟨(1/8), (5/32)⟩, strip250From0.certified 2 (by decide +kernel)⟩

def strip250Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(25/84), (143/480)⟩, ⟨(5/32), (3/16)⟩, strip250From0.certified 3 (by decide +kernel)⟩

def strip250Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(143/480), (167/560)⟩, ⟨(5/32), (3/16)⟩, strip250From0.certified 4 (by decide +kernel)⟩

def strip250Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(167/560), (251/840)⟩, ⟨(1/8), (5/32)⟩, strip250From0.certified 5 (by decide +kernel)⟩

def strip250Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(167/560), (1003/3360)⟩, ⟨(5/32), (3/16)⟩, strip250From0.certified 6 (by decide +kernel)⟩

def strip250Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(1003/3360), (251/840)⟩, ⟨(5/32), (3/16)⟩, strip250From0.certified 7 (by decide +kernel)⟩

def strip250Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(25/84), (167/560)⟩, ⟨(-13/16), (-3/4)⟩, strip250From0.certified 8 (by decide +kernel)⟩

def strip250Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(167/560), (251/840)⟩, ⟨(-13/16), (-3/4)⟩, strip250From0.certified 9 (by decide +kernel)⟩

def strip250Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(25/84), (251/840)⟩, ⟨(-3/4), (-1/2)⟩, strip250From0.certified 10 (by decide +kernel)⟩

def strip250Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(25/84), (251/840)⟩, ⟨(-5/8), (-1/2)⟩, strip250From0.certified 11 (by decide +kernel)⟩

def strip250Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(25/84), (251/840)⟩, ⟨(-1/2), (-3/8)⟩, strip250From0.certified 12 (by decide +kernel)⟩

def strip250Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(25/84), (251/840)⟩, ⟨(-3/8), (-5/16)⟩, strip250From0.certified 13 (by decide +kernel)⟩

def strip250Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(25/84), (251/840)⟩, ⟨(-5/16), (-1/4)⟩, strip250From0.certified 14 (by decide +kernel)⟩

def strip250Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(25/84), (251/840)⟩, ⟨(-1/4), 0⟩, strip250From0.certified 15 (by decide +kernel)⟩

def strip250Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(25/84), (251/840)⟩, ⟨(-1/2), 0⟩, strip250From16.certified 0 (by decide +kernel)⟩

def strip250Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(25/84), (251/840)⟩, ⟨0, (1/4)⟩, strip250From16.certified 1 (by decide +kernel)⟩

def strip250Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(25/84), (251/840)⟩, ⟨(1/4), (1/2)⟩, strip250From16.certified 2 (by decide +kernel)⟩

def strip250Box0 : CountCover :=
  ⟨⟨⟨(25/84), (251/840)⟩, ⟨(-82537/50000), (-77291/100000)⟩, (9581/50000), (5559/6250), (48057/100000), (73701/100000), (9581/50000), (6423/50000), (65267711651542345984987566535674889373030895172346530490287/51907764739861909509475437270121009676502345851560000000000), ⟨(1143027641/2500000000), (4706364227/10000000000)⟩, ⟨(-388449184203899/500000000000000), (-88345749400531/250000000000000)⟩⟩,
   [⟨⟨(25/84), (143/480)⟩, [strip250Cell0, strip250Cell1, strip250Cell2, strip250Cell3, strip250Cell8, strip250Cell10]⟩,
    ⟨⟨(143/480), (167/560)⟩, [strip250Cell0, strip250Cell1, strip250Cell2, strip250Cell4, strip250Cell8, strip250Cell10]⟩,
    ⟨⟨(167/560), (1003/3360)⟩, [strip250Cell0, strip250Cell1, strip250Cell5, strip250Cell6, strip250Cell9, strip250Cell10]⟩,
    ⟨⟨(1003/3360), (2388449184203899/8000000000000000)⟩, [strip250Cell0, strip250Cell1, strip250Cell5, strip250Cell7, strip250Cell9, strip250Cell10]⟩,
    ⟨⟨(2388449184203899/8000000000000000), (251/840)⟩, [strip250Cell1, strip250Cell5, strip250Cell7, strip250Cell9, strip250Cell10]⟩]⟩

theorem strip250Box0_checked : strip250Box0.check 16 = true := by decide +kernel

def strip250Box1 : CountCover :=
  ⟨⟨⟨(25/84), (251/840)⟩, ⟨(-19323/25000), (36093/100000)⟩, (4549/20000), (86671/100000), (50857/100000), (18937/25000), (4549/20000), (15503/100000), (3935169408904524409049897554402410894369109509219823099440763/3135823713383502912673145375297938138364375368837640000000000), ⟨(1143027641/2500000000), (118252383/250000000)⟩, ⟨(-2284990796709/6250000000000), (4268083259619/25000000000000)⟩⟩,
   [⟨⟨(25/84), (251/840)⟩, [strip250Cell11, strip250Cell12, strip250Cell13, strip250Cell14, strip250Cell15]⟩]⟩

theorem strip250Box1_checked : strip250Box1.check 16 = true := by decide +kernel

def strip250Box2 : CountCover :=
  ⟨⟨⟨(25/84), (251/840)⟩, ⟨(9023/25000), (18161/12500)⟩, (16809/100000), (45173/50000), (22771/50000), (70887/100000), (16809/100000), (5603/50000), (7514339136825753860460997981056538598537722967265389/5967069292801361375450227294979176188910920000000000), ⟨(1143027641/2500000000), (293169651/625000000)⟩, ⟨(10313538404743/62500000000000), (5324254031811/7812500000000)⟩⟩,
   [⟨⟨(25/84), (251/840)⟩, [strip250Cell16, strip250Cell17, strip250Cell18]⟩]⟩

theorem strip250Box2_checked : strip250Box2.check 16 = true := by decide +kernel

def strip250Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip250Box0, strip250Box0_checked⟩,
   ⟨strip250Box1, strip250Box1_checked⟩,
   ⟨strip250Box2, strip250Box2_checked⟩]

end Sharp.Step16.CountPlacement
