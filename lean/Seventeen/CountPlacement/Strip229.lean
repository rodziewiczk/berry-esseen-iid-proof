module

public import Seventeen.Cover.Strip229

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip229Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(229/840), (23/84)⟩, ⟨(-1/2), 0⟩, strip229From0.certified 0 (by decide +kernel)⟩

def strip229Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(229/840), (23/84)⟩, ⟨0, (1/8)⟩, strip229From0.certified 1 (by decide +kernel)⟩

def strip229Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(229/840), (23/84)⟩, ⟨(1/8), (3/16)⟩, strip229From0.certified 2 (by decide +kernel)⟩

def strip229Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(229/840), (153/560)⟩, ⟨(-13/16), (-3/4)⟩, strip229From0.certified 3 (by decide +kernel)⟩

def strip229Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(153/560), (23/84)⟩, ⟨(-13/16), (-3/4)⟩, strip229From0.certified 4 (by decide +kernel)⟩

def strip229Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(229/840), (23/84)⟩, ⟨(-3/4), (-1/2)⟩, strip229From0.certified 5 (by decide +kernel)⟩

def strip229Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(229/840), (153/560)⟩, ⟨(-3/4), (-11/16)⟩, strip229From0.certified 6 (by decide +kernel)⟩

def strip229Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(153/560), (23/84)⟩, ⟨(-3/4), (-11/16)⟩, strip229From0.certified 7 (by decide +kernel)⟩

def strip229Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(229/840), (23/84)⟩, ⟨(-11/16), (-5/8)⟩, strip229From0.certified 8 (by decide +kernel)⟩

def strip229Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(229/840), (23/84)⟩, ⟨(-5/8), (-1/2)⟩, strip229From0.certified 9 (by decide +kernel)⟩

def strip229Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(229/840), (23/84)⟩, ⟨(-1/2), (-1/4)⟩, strip229From0.certified 10 (by decide +kernel)⟩

def strip229Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(229/840), (23/84)⟩, ⟨(-1/4), 0⟩, strip229From0.certified 11 (by decide +kernel)⟩

def strip229Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(229/840), (23/84)⟩, ⟨(-1/2), 0⟩, strip229From0.certified 12 (by decide +kernel)⟩

def strip229Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(229/840), (23/84)⟩, ⟨0, (1/2)⟩, strip229From0.certified 13 (by decide +kernel)⟩

def strip229Box0 : CountCover :=
  ⟨⟨⟨(229/840), (23/84)⟩, ⟨(-42633/25000), (-38947/50000)⟩, (18827/100000), (90303/100000), (24543/50000), (9467/12500), (18827/100000), (11273/100000), (779672038290580356717988237733958991599510495963551677414161919/587240358020138925473040003979250737350510179483277312000000000), ⟨(278316579/625000000), (572702713/1250000000)⟩, ⟨(-24416034763329/31250000000000), (-10839595802313/31250000000000)⟩⟩,
   [⟨⟨(229/840), (153/560)⟩, [strip229Cell0, strip229Cell1, strip229Cell2, strip229Cell3, strip229Cell5]⟩,
    ⟨⟨(153/560), (23/84)⟩, [strip229Cell0, strip229Cell1, strip229Cell2, strip229Cell4, strip229Cell5]⟩]⟩

theorem strip229Box0_checked : strip229Box0.check 17 = true := by decide +kernel

def strip229Box1 : CountCover :=
  ⟨⟨⟨(229/840), (23/84)⟩, ⟨(-15579/20000), (33959/100000)⟩, (22713/100000), (88119/100000), (52091/100000), (77239/100000), (22713/100000), (1727/12500), (201737738404201953427876426284235047721694481337886565830051471/152505616434806283074066363323182945942979962853450908000000000), ⟨(278316579/625000000), (1151625093/2500000000)⟩, ⟨(-17941167323847/50000000000000), (39108036533187/250000000000000)⟩⟩,
   [⟨⟨(229/840), (153/560)⟩, [strip229Cell6, strip229Cell8, strip229Cell9, strip229Cell10, strip229Cell11]⟩,
    ⟨⟨(153/560), (23/84)⟩, [strip229Cell7, strip229Cell8, strip229Cell9, strip229Cell10, strip229Cell11]⟩]⟩

theorem strip229Box1_checked : strip229Box1.check 17 = true := by decide +kernel

def strip229Box2 : CountCover :=
  ⟨⟨⟨(229/840), (23/84)⟩, ⟨(16979/50000), (36453/25000)⟩, (3329/20000), (91451/100000), (46707/100000), (18281/25000), (3329/20000), (4971/50000), (58867727576154748472998409726094794149804840608941593/44231085860011598102145417469550351973220064000000000), ⟨(278316579/625000000), (570949107/1250000000)⟩, ⟨(4725537194841/31250000000000), (20812807797471/31250000000000)⟩⟩,
   [⟨⟨(229/840), (23/84)⟩, [strip229Cell12, strip229Cell13]⟩]⟩

theorem strip229Box2_checked : strip229Box2.check 17 = true := by decide +kernel

def strip229Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip229Box0, strip229Box0_checked⟩,
   ⟨strip229Box1, strip229Box1_checked⟩,
   ⟨strip229Box2, strip229Box2_checked⟩]

end Sharp.Seventeen.CountPlacement
