module

public import Step16.Cover.Strip249

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip249Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(83/280), (25/84)⟩, ⟨(-1/2), 0⟩, strip249From0.certified 0 (by decide +kernel)⟩

def strip249Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(83/280), (25/84)⟩, ⟨0, (1/8)⟩, strip249From0.certified 1 (by decide +kernel)⟩

def strip249Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(83/280), (499/1680)⟩, ⟨(1/8), (5/32)⟩, strip249From0.certified 2 (by decide +kernel)⟩

def strip249Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(83/280), (997/3360)⟩, ⟨(5/32), (11/64)⟩, strip249From0.certified 3 (by decide +kernel)⟩

def strip249Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(83/280), (1993/6720)⟩, ⟨(11/64), (3/16)⟩, strip249From0.certified 4 (by decide +kernel)⟩

def strip249Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(1993/6720), (997/3360)⟩, ⟨(11/64), (3/16)⟩, strip249From0.certified 5 (by decide +kernel)⟩

def strip249Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(997/3360), (499/1680)⟩, ⟨(5/32), (3/16)⟩, strip249From0.certified 6 (by decide +kernel)⟩

def strip249Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(499/1680), (25/84)⟩, ⟨(1/8), (5/32)⟩, strip249From0.certified 7 (by decide +kernel)⟩

def strip249Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(499/1680), (333/1120)⟩, ⟨(5/32), (3/16)⟩, strip249From0.certified 8 (by decide +kernel)⟩

def strip249Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(333/1120), (25/84)⟩, ⟨(5/32), (11/64)⟩, strip249From0.certified 9 (by decide +kernel)⟩

def strip249Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(333/1120), (1999/6720)⟩, ⟨(-53/64), (-13/16)⟩, strip249From0.certified 10 (by decide +kernel)⟩

def strip249Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(1999/6720), (25/84)⟩, ⟨(-53/64), (-13/16)⟩, strip249From0.certified 11 (by decide +kernel)⟩

def strip249Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(83/280), (499/1680)⟩, ⟨(-13/16), (-25/32)⟩, strip249From0.certified 12 (by decide +kernel)⟩

def strip249Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(83/280), (499/1680)⟩, ⟨(-25/32), (-3/4)⟩, strip249From0.certified 13 (by decide +kernel)⟩

def strip249Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(499/1680), (25/84)⟩, ⟨(-13/16), (-25/32)⟩, strip249From0.certified 14 (by decide +kernel)⟩

def strip249Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(499/1680), (25/84)⟩, ⟨(-25/32), (-3/4)⟩, strip249From0.certified 15 (by decide +kernel)⟩

def strip249Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(83/280), (25/84)⟩, ⟨(-3/4), (-1/2)⟩, strip249From16.certified 0 (by decide +kernel)⟩

def strip249Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(83/280), (25/84)⟩, ⟨(-5/8), (-1/2)⟩, strip249From16.certified 1 (by decide +kernel)⟩

def strip249Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(83/280), (25/84)⟩, ⟨(-1/2), (-3/8)⟩, strip249From16.certified 2 (by decide +kernel)⟩

def strip249Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(83/280), (25/84)⟩, ⟨(-3/8), (-5/16)⟩, strip249From16.certified 3 (by decide +kernel)⟩

def strip249Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(83/280), (25/84)⟩, ⟨(-5/16), (-1/4)⟩, strip249From16.certified 4 (by decide +kernel)⟩

def strip249Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(83/280), (25/84)⟩, ⟨(-1/4), 0⟩, strip249From16.certified 5 (by decide +kernel)⟩

def strip249Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(83/280), (25/84)⟩, ⟨(-1/2), 0⟩, strip249From16.certified 6 (by decide +kernel)⟩

def strip249Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(83/280), (25/84)⟩, ⟨0, (1/4)⟩, strip249From16.certified 7 (by decide +kernel)⟩

def strip249Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(83/280), (25/84)⟩, ⟨(1/4), (1/2)⟩, strip249From16.certified 8 (by decide +kernel)⟩

def strip249Box0 : CountCover :=
  ⟨⟨⟨(83/280), (25/84)⟩, ⟨(-41379/25000), (-77291/100000)⟩, (19517/100000), (71/80), (4853/10000), (74359/100000), (19517/100000), (653/5000), (52391196787061054391542234108237401521170649053348277480361/41574593225058110097879530378401199060730198632382000000000), ⟨(570852807/1250000000), (470361643/1000000000)⟩, ⟨(-19463094425697/25000000000000), (-44121784305837/125000000000000)⟩⟩,
   [⟨⟨(83/280), (1993/6720)⟩, [strip249Cell0, strip249Cell1, strip249Cell2, strip249Cell3, strip249Cell4, strip249Cell12, strip249Cell13, strip249Cell16]⟩,
    ⟨⟨(1993/6720), (997/3360)⟩, [strip249Cell0, strip249Cell1, strip249Cell2, strip249Cell3, strip249Cell5, strip249Cell12, strip249Cell13, strip249Cell16]⟩,
    ⟨⟨(997/3360), (499/1680)⟩, [strip249Cell0, strip249Cell1, strip249Cell2, strip249Cell6, strip249Cell12, strip249Cell13, strip249Cell16]⟩,
    ⟨⟨(499/1680), (333/1120)⟩, [strip249Cell0, strip249Cell1, strip249Cell7, strip249Cell8, strip249Cell14, strip249Cell15, strip249Cell16]⟩,
    ⟨⟨(333/1120), (1999/6720)⟩, [strip249Cell0, strip249Cell1, strip249Cell7, strip249Cell9, strip249Cell10, strip249Cell14, strip249Cell15, strip249Cell16]⟩,
    ⟨⟨(1999/6720), (25/84)⟩, [strip249Cell0, strip249Cell1, strip249Cell7, strip249Cell9, strip249Cell11, strip249Cell14, strip249Cell15, strip249Cell16]⟩]⟩

theorem strip249Box0_checked : strip249Box0.check 16 = true := by decide +kernel

def strip249Box1 : CountCover :=
  ⟨⟨⟨(83/280), (25/84)⟩, ⟨(-19323/25000), (36093/100000)⟩, (5759/25000), (8651/10000), (51269/100000), (76233/100000), (5759/25000), (7831/50000), (9296754189104416838791677970614266094903116811209873528791/7392158018871710784265143552158692331027150394090750000000), ⟨(570852807/1250000000), (4726938229/10000000000)⟩, ⟨(-91338627398967/250000000000000), (170609381499297/1000000000000000)⟩⟩,
   [⟨⟨(83/280), (25/84)⟩, [strip249Cell17, strip249Cell18, strip249Cell19, strip249Cell20, strip249Cell21]⟩]⟩

theorem strip249Box1_checked : strip249Box1.check 16 = true := by decide +kernel

def strip249Box2 : CountCover :=
  ⟨⟨⟨(83/280), (25/84)⟩, ⟨(9023/25000), (147067/100000)⟩, (4311/25000), (45059/50000), (23043/50000), (447/625), (4311/25000), (11419/100000), (41919420631315210247029504932967062448158105024269/33222952190363710062921779251814325666438000000000), ⟨(570852807/1250000000), (4688490697/10000000000)⟩, ⟨(5150804877561/31250000000000), (689522261335699/1000000000000000)⟩⟩,
   [⟨⟨(83/280), (25/84)⟩, [strip249Cell22, strip249Cell23, strip249Cell24]⟩]⟩

theorem strip249Box2_checked : strip249Box2.check 16 = true := by decide +kernel

def strip249Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip249Box0, strip249Box0_checked⟩,
   ⟨strip249Box1, strip249Box1_checked⟩,
   ⟨strip249Box2, strip249Box2_checked⟩]

end Sharp.Step16.CountPlacement
