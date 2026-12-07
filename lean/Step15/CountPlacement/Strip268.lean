module

public import Step15.Cover.Strip268

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip268Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(67/210), (269/840)⟩, ⟨0, (1/8)⟩, strip268From0.certified 0 (by decide +kernel)⟩

def strip268Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(67/210), (179/560)⟩, ⟨(1/8), (3/16)⟩, strip268From0.certified 1 (by decide +kernel)⟩

def strip268Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(179/560), (269/840)⟩, ⟨(1/8), (3/16)⟩, strip268From0.certified 2 (by decide +kernel)⟩

def strip268Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(67/210), (269/840)⟩, ⟨(-13/16), (-3/4)⟩, strip268From0.certified 3 (by decide +kernel)⟩

def strip268Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(67/210), (269/840)⟩, ⟨(-3/4), (-1/2)⟩, strip268From0.certified 4 (by decide +kernel)⟩

def strip268Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(67/210), (398852915938549/1250000000000000)⟩, ⟨(-1/2), 0⟩, strip268From0.certified 5 (by decide +kernel)⟩

def strip268Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(67/210), (269/840)⟩, ⟨0, (1/16)⟩, strip268From0.certified 6 (by decide +kernel)⟩

def strip268Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(67/210), (179/560)⟩, ⟨(1/16), (1/8)⟩, strip268From0.certified 7 (by decide +kernel)⟩

def strip268Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(179/560), (269/840)⟩, ⟨(1/16), (1/8)⟩, strip268From0.certified 8 (by decide +kernel)⟩

def strip268Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(67/210), (179/560)⟩, ⟨(1/8), (5/32)⟩, strip268From0.certified 9 (by decide +kernel)⟩

def strip268Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(67/210), (1073/3360)⟩, ⟨(5/32), (11/64)⟩, strip268From0.certified 10 (by decide +kernel)⟩

def strip268Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(67/210), (1073/3360)⟩, ⟨(-53/64), (-13/16)⟩, strip268From0.certified 11 (by decide +kernel)⟩

def strip268Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(1073/3360), (179/560)⟩, ⟨(5/32), (3/16)⟩, strip268From0.certified 12 (by decide +kernel)⟩

def strip268Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(179/560), (269/840)⟩, ⟨(1/8), (5/32)⟩, strip268From0.certified 13 (by decide +kernel)⟩

def strip268Cell14 : CountRectangle :=
  ⟨14, 4, ⟨(179/560), (215/672)⟩, ⟨(5/32), (3/16)⟩, strip268From0.certified 14 (by decide +kernel)⟩

def strip268Cell15 : CountRectangle :=
  ⟨15, 4, ⟨(215/672), (269/840)⟩, ⟨(5/32), (3/16)⟩, strip268From0.certified 15 (by decide +kernel)⟩

def strip268Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(67/210), (179/560)⟩, ⟨(-13/16), (-3/4)⟩, strip268From16.certified 0 (by decide +kernel)⟩

def strip268Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(179/560), (269/840)⟩, ⟨(-13/16), (-3/4)⟩, strip268From16.certified 1 (by decide +kernel)⟩

def strip268Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(67/210), (269/840)⟩, ⟨(-3/4), (-1/2)⟩, strip268From16.certified 2 (by decide +kernel)⟩

def strip268Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(67/210), (269/840)⟩, ⟨(-5/8), (-1/2)⟩, strip268From16.certified 3 (by decide +kernel)⟩

def strip268Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(67/210), (269/840)⟩, ⟨(-1/2), (-3/8)⟩, strip268From16.certified 4 (by decide +kernel)⟩

def strip268Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(67/210), (269/840)⟩, ⟨(-3/8), (-5/16)⟩, strip268From16.certified 5 (by decide +kernel)⟩

def strip268Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(67/210), (269/840)⟩, ⟨(-5/16), (-1/4)⟩, strip268From16.certified 6 (by decide +kernel)⟩

def strip268Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(67/210), (269/840)⟩, ⟨(-1/4), 0⟩, strip268From16.certified 7 (by decide +kernel)⟩

def strip268Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(67/210), (269/840)⟩, ⟨(-1/2), 0⟩, strip268From16.certified 8 (by decide +kernel)⟩

def strip268Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(67/210), (269/840)⟩, ⟨0, (1/4)⟩, strip268From16.certified 9 (by decide +kernel)⟩

def strip268Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(67/210), (269/840)⟩, ⟨(1/4), (1/2)⟩, strip268From16.certified 10 (by decide +kernel)⟩

def strip268Box0 : CountCover :=
  ⟨⟨⟨(67/210), (269/840)⟩, ⟨(-40497/25000), (-77343/100000)⟩, (3189/20000), (89743/100000), (22443/50000), (69219/100000), (3189/20000), (12091/100000), (242034917953/200000000000), ⟨(4661075367/10000000000), (1194559693/2500000000)⟩, ⟨(-48376083887421/62500000000000), (-360501552109881/1000000000000000)⟩⟩,
   [⟨⟨(67/210), (179/560)⟩, [strip268Cell0, strip268Cell1, strip268Cell3, strip268Cell4]⟩,
    ⟨⟨(179/560), (269/840)⟩, [strip268Cell0, strip268Cell2, strip268Cell3, strip268Cell4]⟩]⟩

theorem strip268Box0_checked : strip268Box0.check 15 = true := by decide +kernel

def strip268Box1 : CountCover :=
  ⟨⟨⟨(67/210), (269/840)⟩, ⟨(-82019/50000), (-77343/100000)⟩, (3613/20000), (17683/20000), (1167/2500), (71077/100000), (3613/20000), (1647/12500), (61791867912449764395578047084823026651695900325572305357820851/51172869602646428056292923780288116026908014870874650000000000), ⟨(4661075367/10000000000), (2396502613/5000000000)⟩, ⟨(-196558747815647/250000000000000), (-360501552109881/1000000000000000)⟩⟩,
   [⟨⟨(67/210), (398852915938549/1250000000000000)⟩, [strip268Cell5, strip268Cell6, strip268Cell7, strip268Cell9, strip268Cell10, strip268Cell11, strip268Cell16, strip268Cell18]⟩,
    ⟨⟨(398852915938549/1250000000000000), (1073/3360)⟩, [strip268Cell6, strip268Cell7, strip268Cell9, strip268Cell10, strip268Cell11, strip268Cell16, strip268Cell18]⟩,
    ⟨⟨(1073/3360), (179/560)⟩, [strip268Cell6, strip268Cell7, strip268Cell9, strip268Cell12, strip268Cell16, strip268Cell18]⟩,
    ⟨⟨(179/560), (215/672)⟩, [strip268Cell6, strip268Cell8, strip268Cell13, strip268Cell14, strip268Cell17, strip268Cell18]⟩,
    ⟨⟨(215/672), (269/840)⟩, [strip268Cell6, strip268Cell8, strip268Cell13, strip268Cell15, strip268Cell17, strip268Cell18]⟩]⟩

theorem strip268Box1_checked : strip268Box1.check 15 = true := by decide +kernel

def strip268Box2 : CountCover :=
  ⟨⟨⟨(67/210), (269/840)⟩, ⟨(-2417/3125), (40033/100000)⟩, (22767/100000), (85313/100000), (25311/50000), (74907/100000), (22767/100000), (16807/100000), (723607432579744509981469073007041688597697864207275889844058239393365337/599937910553535128098697478705091938760667952068257537138900800000000000), ⟨(4661075367/10000000000), (4825594861/10000000000)⟩, ⟨(-11663462779037/31250000000000), (193183039070413/1000000000000000)⟩⟩,
   [⟨⟨(67/210), (269/840)⟩, [strip268Cell19, strip268Cell20, strip268Cell21, strip268Cell22, strip268Cell23]⟩]⟩

theorem strip268Box2_checked : strip268Box2.check 15 = true := by decide +kernel

def strip268Box3 : CountCover :=
  ⟨⟨⟨(67/210), (269/840)⟩, ⟨(1251/3125), (3561/2500)⟩, (8299/50000), (89389/100000), (4521/10000), (17313/25000), (8299/50000), (3029/25000), (9157716642565130282405130456842706967928996485175563563875513/7577688019994231362956229018589400928650353287970400000000000), ⟨(4661075367/10000000000), (4782791977/10000000000)⟩, ⟨(5831005284117/31250000000000), (17031522230097/25000000000000)⟩⟩,
   [⟨⟨(67/210), (269/840)⟩, [strip268Cell24, strip268Cell25, strip268Cell26]⟩]⟩

theorem strip268Box3_checked : strip268Box3.check 15 = true := by decide +kernel

def strip268Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip268Box0, strip268Box0_checked⟩,
   ⟨strip268Box1, strip268Box1_checked⟩,
   ⟨strip268Box2, strip268Box2_checked⟩,
   ⟨strip268Box3, strip268Box3_checked⟩]

end Sharp.Step15.CountPlacement
