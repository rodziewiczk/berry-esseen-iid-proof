module

public import Step16.Cover.Strip289

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip289Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(289/840), (29/84)⟩, ⟨(-1/2), 0⟩, strip289From0.certified 0 (by decide +kernel)⟩

def strip289Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(289/840), (29/84)⟩, ⟨0, (1/4)⟩, strip289From0.certified 1 (by decide +kernel)⟩

def strip289Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(289/840), (193/560)⟩, ⟨(1/8), (5/32)⟩, strip289From0.certified 2 (by decide +kernel)⟩

def strip289Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(289/840), (1157/3360)⟩, ⟨(5/32), (3/16)⟩, strip289From0.certified 3 (by decide +kernel)⟩

def strip289Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(1157/3360), (193/560)⟩, ⟨(5/32), (3/16)⟩, strip289From0.certified 4 (by decide +kernel)⟩

def strip289Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(193/560), (29/84)⟩, ⟨(1/8), (5/32)⟩, strip289From0.certified 5 (by decide +kernel)⟩

def strip289Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(193/560), (1159/3360)⟩, ⟨(5/32), (3/16)⟩, strip289From0.certified 6 (by decide +kernel)⟩

def strip289Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(1159/3360), (29/84)⟩, ⟨(5/32), (3/16)⟩, strip289From0.certified 7 (by decide +kernel)⟩

def strip289Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(289/840), (29/84)⟩, ⟨(-13/16), (-3/4)⟩, strip289From0.certified 8 (by decide +kernel)⟩

def strip289Cell9 : CountRectangle :=
  ⟨9, 6, ⟨(289/840), (29/84)⟩, ⟨(-3/4), (-1/2)⟩, strip289From0.certified 9 (by decide +kernel)⟩

def strip289Cell10 : CountRectangle :=
  ⟨10, 6, ⟨(289/840), (29/84)⟩, ⟨(-1/2), 0⟩, strip289From0.certified 10 (by decide +kernel)⟩

def strip289Cell11 : CountRectangle :=
  ⟨11, 6, ⟨(289/840), (29/84)⟩, ⟨(-1/2), 0⟩, strip289From0.certified 11 (by decide +kernel)⟩

def strip289Cell12 : CountRectangle :=
  ⟨12, 6, ⟨(289/840), (29/84)⟩, ⟨0, (1/2)⟩, strip289From0.certified 12 (by decide +kernel)⟩

def strip289Box0 : CountCover :=
  ⟨⟨⟨(289/840), (29/84)⟩, ⟨(-74851/50000), (-9503/12500)⟩, (11821/100000), (37/40), (7629/20000), (59033/100000), (11821/100000), (77/800), (242003426219/210000000000), ⟨(4750566859/10000000000), (603941323/1250000000)⟩, ⟨(-45205611967873/62500000000000), (-45144636861077/125000000000000)⟩⟩,
   [⟨⟨(289/840), (29/84)⟩, [strip289Cell0, strip289Cell1]⟩]⟩

theorem strip289Box0_checked : strip289Box0.check 16 = true := by decide +kernel

def strip289Box1 : CountCover :=
  ⟨⟨⟨(289/840), (29/84)⟩, ⟨(-3041/4000), (36937/100000)⟩, (7447/50000), (22641/25000), (10063/25000), (61521/100000), (7447/50000), (12041/100000), (242003426219/210000000000), ⟨(4750566859/10000000000), (4851365817/10000000000)⟩, ⟨(-14753003449497/40000000000000), (179194899182529/1000000000000000)⟩⟩,
   [⟨⟨(289/840), (1157/3360)⟩, [strip289Cell2, strip289Cell3, strip289Cell8, strip289Cell9, strip289Cell10]⟩,
    ⟨⟨(1157/3360), (193/560)⟩, [strip289Cell2, strip289Cell4, strip289Cell8, strip289Cell9, strip289Cell10]⟩,
    ⟨⟨(193/560), (1159/3360)⟩, [strip289Cell5, strip289Cell6, strip289Cell8, strip289Cell9, strip289Cell10]⟩,
    ⟨⟨(1159/3360), (29/84)⟩, [strip289Cell5, strip289Cell7, strip289Cell8, strip289Cell9, strip289Cell10]⟩]⟩

theorem strip289Box1_checked : strip289Box1.check 16 = true := by decide +kernel

def strip289Box2 : CountCover :=
  ⟨⟨⟨(289/840), (29/84)⟩, ⟨(4617/12500), (109561/100000)⟩, (9119/100000), (47067/50000), (881/2500), (56159/100000), (9119/100000), (7509/100000), (242003426219/210000000000), ⟨(4750566859/10000000000), (1203505629/2500000000)⟩, ⟨(21933367188003/125000000000000), (131857280218869/250000000000000)⟩⟩,
   [⟨⟨(289/840), (29/84)⟩, [strip289Cell11, strip289Cell12]⟩]⟩

theorem strip289Box2_checked : strip289Box2.check 16 = true := by decide +kernel

def strip289Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip289Box0, strip289Box0_checked⟩,
   ⟨strip289Box1, strip289Box1_checked⟩,
   ⟨strip289Box2, strip289Box2_checked⟩]

end Sharp.Step16.CountPlacement
