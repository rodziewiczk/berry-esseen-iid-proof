module

public import Seventeen.Cover.Strip268

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip268Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(67/210), (269/840)⟩, ⟨(-1/2), (-3/8)⟩, strip268From0.certified 0 (by decide +kernel)⟩

def strip268Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(67/210), (179/560)⟩, ⟨(-3/8), (-5/16)⟩, strip268From0.certified 1 (by decide +kernel)⟩

def strip268Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(179/560), (269/840)⟩, ⟨(-3/8), (-5/16)⟩, strip268From0.certified 2 (by decide +kernel)⟩

def strip268Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(67/210), (179/560)⟩, ⟨(-5/16), (-1/4)⟩, strip268From0.certified 3 (by decide +kernel)⟩

def strip268Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(179/560), (269/840)⟩, ⟨(-5/16), (-1/4)⟩, strip268From0.certified 4 (by decide +kernel)⟩

def strip268Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(67/210), (269/840)⟩, ⟨(-1/4), (-1/8)⟩, strip268From0.certified 5 (by decide +kernel)⟩

def strip268Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(67/210), (269/840)⟩, ⟨(-1/8), 0⟩, strip268From0.certified 6 (by decide +kernel)⟩

def strip268Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(67/210), (179/560)⟩, ⟨0, (1/32)⟩, strip268From0.certified 7 (by decide +kernel)⟩

def strip268Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(67/210), (1073/3360)⟩, ⟨(1/32), (1/16)⟩, strip268From0.certified 8 (by decide +kernel)⟩

def strip268Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(1073/3360), (179/560)⟩, ⟨(1/32), (1/16)⟩, strip268From0.certified 9 (by decide +kernel)⟩

def strip268Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(179/560), (269/840)⟩, ⟨0, (1/32)⟩, strip268From0.certified 10 (by decide +kernel)⟩

def strip268Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(179/560), (215/672)⟩, ⟨(1/32), (1/16)⟩, strip268From0.certified 11 (by decide +kernel)⟩

def strip268Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(215/672), (269/840)⟩, ⟨(1/32), (1/16)⟩, strip268From0.certified 12 (by decide +kernel)⟩

def strip268Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(67/210), (1073/3360)⟩, ⟨(1/16), (5/64)⟩, strip268From0.certified 13 (by decide +kernel)⟩

def strip268Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(1073/3360), (179/560)⟩, ⟨(1/16), (5/64)⟩, strip268From0.certified 14 (by decide +kernel)⟩

def strip268Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(1357238705180839/4250000000000000), (19010045936265873/59500000000000000)⟩, ⟨(5/64), (3/32)⟩, strip268From0.certified 15 (by decide +kernel)⟩

def strip268Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(19010045936265873/59500000000000000), (179/560)⟩, ⟨(5/64), (3/32)⟩, strip268From16.certified 0 (by decide +kernel)⟩

def strip268Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(179/560), (215/672)⟩, ⟨(1/16), (5/64)⟩, strip268From16.certified 1 (by decide +kernel)⟩

def strip268Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(179/560), (307/960)⟩, ⟨(5/64), (3/32)⟩, strip268From16.certified 2 (by decide +kernel)⟩

def strip268Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(307/960), (215/672)⟩, ⟨(5/64), (3/32)⟩, strip268From16.certified 3 (by decide +kernel)⟩

def strip268Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(215/672), (269/840)⟩, ⟨(1/16), (5/64)⟩, strip268From16.certified 4 (by decide +kernel)⟩

def strip268Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(215/672), (717/2240)⟩, ⟨(5/64), (3/32)⟩, strip268From16.certified 5 (by decide +kernel)⟩

def strip268Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(717/2240), (269/840)⟩, ⟨(5/64), (3/32)⟩, strip268From16.certified 6 (by decide +kernel)⟩

def strip268Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(67/210), (179/560)⟩, ⟨(1/16), (1/8)⟩, strip268From16.certified 7 (by decide +kernel)⟩

def strip268Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(179/560), (269/840)⟩, ⟨(1/16), (1/8)⟩, strip268From16.certified 8 (by decide +kernel)⟩

def strip268Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(67/210), (1073/3360)⟩, ⟨(1/8), (5/32)⟩, strip268From16.certified 9 (by decide +kernel)⟩

def strip268Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(1073/3360), (179/560)⟩, ⟨(1/8), (5/32)⟩, strip268From16.certified 10 (by decide +kernel)⟩

def strip268Cell27 : CountRectangle :=
  ⟨27, 6, ⟨(67/210), (1073/3360)⟩, ⟨(-27/32), (-13/16)⟩, strip268From16.certified 11 (by decide +kernel)⟩

def strip268Cell28 : CountRectangle :=
  ⟨28, 6, ⟨(1073/3360), (179/560)⟩, ⟨(-27/32), (-13/16)⟩, strip268From16.certified 12 (by decide +kernel)⟩

def strip268Cell29 : CountRectangle :=
  ⟨29, 5, ⟨(179/560), (215/672)⟩, ⟨(1/8), (5/32)⟩, strip268From16.certified 13 (by decide +kernel)⟩

def strip268Cell30 : CountRectangle :=
  ⟨30, 5, ⟨(215/672), (269/840)⟩, ⟨(1/8), (5/32)⟩, strip268From16.certified 14 (by decide +kernel)⟩

def strip268Cell31 : CountRectangle :=
  ⟨31, 6, ⟨(179/560), (215/672)⟩, ⟨(-27/32), (-13/16)⟩, strip268From16.certified 15 (by decide +kernel)⟩

def strip268Cell32 : CountRectangle :=
  ⟨32, 6, ⟨(215/672), (269/840)⟩, ⟨(-27/32), (-13/16)⟩, strip268From32.certified 0 (by decide +kernel)⟩

def strip268Cell33 : CountRectangle :=
  ⟨33, 6, ⟨(67/210), (269/840)⟩, ⟨(-13/16), (-3/4)⟩, strip268From32.certified 1 (by decide +kernel)⟩

def strip268Cell34 : CountRectangle :=
  ⟨34, 6, ⟨(67/210), (269/840)⟩, ⟨(-3/4), (-1/2)⟩, strip268From32.certified 2 (by decide +kernel)⟩

def strip268Cell35 : CountRectangle :=
  ⟨35, 6, ⟨(67/210), (269/840)⟩, ⟨(-1/2), 0⟩, strip268From32.certified 3 (by decide +kernel)⟩

def strip268Cell36 : CountRectangle :=
  ⟨36, 6, ⟨(67/210), (269/840)⟩, ⟨(-1/2), 0⟩, strip268From32.certified 4 (by decide +kernel)⟩

def strip268Cell37 : CountRectangle :=
  ⟨37, 6, ⟨(67/210), (269/840)⟩, ⟨0, (1/2)⟩, strip268From32.certified 5 (by decide +kernel)⟩

def strip268Box0 : CountCover :=
  ⟨⟨⟨(67/210), (269/840)⟩, ⟨(-186247/100000), (-18817/25000)⟩, (3013/12500), (86209/100000), (12377/25000), (14729/20000), (3013/12500), (219/1250), (813721468851175241356014592759670282429963615503174808115958961/675660716666880295432345985520721602237024595392602400000000000), ⟨(4661075367/10000000000), (37618991/78125000)⟩, ⟨(-7006424216777/7812500000000), (-87707455180839/250000000000000)⟩⟩,
   [⟨⟨(67/210), (1073/3360)⟩, [strip268Cell0, strip268Cell1, strip268Cell3, strip268Cell5, strip268Cell6, strip268Cell7, strip268Cell8, strip268Cell13]⟩,
    ⟨⟨(1073/3360), (1357238705180839/4250000000000000)⟩, [strip268Cell0, strip268Cell1, strip268Cell3, strip268Cell5, strip268Cell6, strip268Cell7, strip268Cell9, strip268Cell14]⟩,
    ⟨⟨(1357238705180839/4250000000000000), (19010045936265873/59500000000000000)⟩, [strip268Cell0, strip268Cell1, strip268Cell3, strip268Cell5, strip268Cell6, strip268Cell7, strip268Cell9, strip268Cell14, strip268Cell15]⟩,
    ⟨⟨(19010045936265873/59500000000000000), (179/560)⟩, [strip268Cell0, strip268Cell1, strip268Cell3, strip268Cell5, strip268Cell6, strip268Cell7, strip268Cell9, strip268Cell14, strip268Cell16]⟩,
    ⟨⟨(179/560), (307/960)⟩, [strip268Cell0, strip268Cell2, strip268Cell4, strip268Cell5, strip268Cell6, strip268Cell10, strip268Cell11, strip268Cell17, strip268Cell18]⟩,
    ⟨⟨(307/960), (215/672)⟩, [strip268Cell0, strip268Cell2, strip268Cell4, strip268Cell5, strip268Cell6, strip268Cell10, strip268Cell11, strip268Cell17, strip268Cell19]⟩,
    ⟨⟨(215/672), (717/2240)⟩, [strip268Cell0, strip268Cell2, strip268Cell4, strip268Cell5, strip268Cell6, strip268Cell10, strip268Cell12, strip268Cell20, strip268Cell21]⟩,
    ⟨⟨(717/2240), (269/840)⟩, [strip268Cell0, strip268Cell2, strip268Cell4, strip268Cell5, strip268Cell6, strip268Cell10, strip268Cell12, strip268Cell20, strip268Cell22]⟩]⟩

theorem strip268Box0_checked : strip268Box0.check 17 = true := by decide +kernel

def strip268Box1 : CountCover :=
  ⟨⟨⟨(67/210), (269/840)⟩, ⟨(-75269/100000), (35709/100000)⟩, (8053/50000), (45421/50000), (41393/100000), (64661/100000), (8053/50000), (5917/50000), (242034917953/200000000000), ⟨(4661075367/10000000000), (4766128149/10000000000)⟩, ⟨(-358741699647081/1000000000000000), (170193670072641/1000000000000000)⟩⟩,
   [⟨⟨(67/210), (1073/3360)⟩, [strip268Cell23, strip268Cell25, strip268Cell27, strip268Cell33, strip268Cell34, strip268Cell35]⟩,
    ⟨⟨(1073/3360), (179/560)⟩, [strip268Cell23, strip268Cell26, strip268Cell28, strip268Cell33, strip268Cell34, strip268Cell35]⟩,
    ⟨⟨(179/560), (215/672)⟩, [strip268Cell24, strip268Cell29, strip268Cell31, strip268Cell33, strip268Cell34, strip268Cell35]⟩,
    ⟨⟨(215/672), (269/840)⟩, [strip268Cell24, strip268Cell30, strip268Cell32, strip268Cell33, strip268Cell34, strip268Cell35]⟩]⟩

theorem strip268Box1_checked : strip268Box1.check 17 = true := by decide +kernel

def strip268Box2 : CountCover :=
  ⟨⟨⟨(67/210), (269/840)⟩, ⟨(8927/25000), (65231/50000)⟩, (12909/100000), (92831/100000), (4087/10000), (64103/100000), (12909/100000), (9507/100000), (242034917953/200000000000), ⟨(4661075367/10000000000), (1186589617/2500000000)⟩, ⟨(41609419801209/250000000000000), (77402427306527/125000000000000)⟩⟩,
   [⟨⟨(67/210), (269/840)⟩, [strip268Cell36, strip268Cell37]⟩]⟩

theorem strip268Box2_checked : strip268Box2.check 17 = true := by decide +kernel

def strip268Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip268Box0, strip268Box0_checked⟩,
   ⟨strip268Box1, strip268Box1_checked⟩,
   ⟨strip268Box2, strip268Box2_checked⟩]

end Sharp.Seventeen.CountPlacement
