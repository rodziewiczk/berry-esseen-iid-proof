module

public import Step15.Cover.Strip290

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip290Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(29/84), (97/280)⟩, ⟨(1/4), (1/2)⟩, strip290From0.certified 0 (by decide +kernel)⟩

def strip290Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(29/84), (97/280)⟩, ⟨(-1/2), 0⟩, strip290From0.certified 1 (by decide +kernel)⟩

def strip290Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(29/84), (97/280)⟩, ⟨(-1/2), 0⟩, strip290From0.certified 2 (by decide +kernel)⟩

def strip290Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(29/84), (97/280)⟩, ⟨0, (1/8)⟩, strip290From0.certified 3 (by decide +kernel)⟩

def strip290Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(29/84), (83/240)⟩, ⟨(1/8), (3/16)⟩, strip290From0.certified 4 (by decide +kernel)⟩

def strip290Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(83/240), (97/280)⟩, ⟨(1/8), (3/16)⟩, strip290From0.certified 5 (by decide +kernel)⟩

def strip290Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(29/84), (97/280)⟩, ⟨(3/16), (1/4)⟩, strip290From0.certified 6 (by decide +kernel)⟩

def strip290Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(29/84), (97/280)⟩, ⟨(1/4), (1/2)⟩, strip290From0.certified 7 (by decide +kernel)⟩

def strip290Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(29/84), (97/280)⟩, ⟨(-1/2), 0⟩, strip290From0.certified 8 (by decide +kernel)⟩

def strip290Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(29/84), (97/280)⟩, ⟨0, (1/8)⟩, strip290From0.certified 9 (by decide +kernel)⟩

def strip290Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(29/84), (83/240)⟩, ⟨(1/8), (5/32)⟩, strip290From0.certified 10 (by decide +kernel)⟩

def strip290Cell11 : CountRectangle :=
  ⟨11, 6, ⟨(29/84), (83/240)⟩, ⟨(-27/32), (-13/16)⟩, strip290From0.certified 11 (by decide +kernel)⟩

def strip290Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(83/240), (97/280)⟩, ⟨(1/8), (5/32)⟩, strip290From0.certified 12 (by decide +kernel)⟩

def strip290Cell13 : CountRectangle :=
  ⟨13, 6, ⟨(83/240), (97/280)⟩, ⟨(-27/32), (-13/16)⟩, strip290From0.certified 13 (by decide +kernel)⟩

def strip290Cell14 : CountRectangle :=
  ⟨14, 6, ⟨(29/84), (97/280)⟩, ⟨(-13/16), (-3/4)⟩, strip290From0.certified 14 (by decide +kernel)⟩

def strip290Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(29/84), (97/280)⟩, ⟨(1/4), (1/2)⟩, strip290From0.certified 15 (by decide +kernel)⟩

def strip290Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(29/84), (97/280)⟩, ⟨0, (1/2)⟩, strip290From16.certified 0 (by decide +kernel)⟩

def strip290Cell17 : CountRectangle :=
  ⟨17, 6, ⟨(29/84), (97/280)⟩, ⟨(-1/2), 0⟩, strip290From16.certified 1 (by decide +kernel)⟩

def strip290Box0 : CountCover :=
  ⟨⟨⟨(29/84), (97/280)⟩, ⟨(-154407/100000), (-7727/10000)⟩, (14117/100000), (45247/50000), (10349/25000), (31281/50000), (14117/100000), (5729/50000), (3219775807313/2800000000000), ⟨(4754458463/10000000000), (4856203761/10000000000)⟩, ⟨(-749831854124727/1000000000000000), (-36737700543601/100000000000000)⟩⟩,
   [⟨⟨(29/84), (97/280)⟩, [strip290Cell0, strip290Cell1]⟩]⟩

theorem strip290Box0_checked : strip290Box0.check 15 = true := by decide +kernel

def strip290Box1 : CountCover :=
  ⟨⟨⟨(29/84), (97/280)⟩, ⟨(-77271/100000), (20041/50000)⟩, (7471/50000), (89869/100000), (5219/12500), (7913/12500), (7471/50000), (1567/12500), (3219775807313/2800000000000), ⟨(4754458463/10000000000), (4861863323/10000000000)⟩, ⟨(-375681040831533/1000000000000000), (97436602856243/500000000000000)⟩⟩,
   [⟨⟨(29/84), (83/240)⟩, [strip290Cell2, strip290Cell3, strip290Cell4, strip290Cell6, strip290Cell7]⟩,
    ⟨⟨(83/240), (97/280)⟩, [strip290Cell2, strip290Cell3, strip290Cell5, strip290Cell6, strip290Cell7]⟩]⟩

theorem strip290Box1_checked : strip290Box1.check 15 = true := by decide +kernel

def strip290Box2 : CountCover :=
  ⟨⟨⟨(29/84), (97/280)⟩, ⟨(-77271/100000), (20041/50000)⟩, (486/3125), (17907/20000), (21/50), (31701/50000), (486/3125), (12553/100000), (3219775807313/2800000000000), ⟨(4754458463/10000000000), (608255467/1250000000)⟩, ⟨(-47000508190557/125000000000000), (12190047814147/62500000000000)⟩⟩,
   [⟨⟨(29/84), (83/240)⟩, [strip290Cell8, strip290Cell9, strip290Cell10, strip290Cell11, strip290Cell14, strip290Cell15]⟩,
    ⟨⟨(83/240), (97/280)⟩, [strip290Cell8, strip290Cell9, strip290Cell12, strip290Cell13, strip290Cell14, strip290Cell15]⟩]⟩

theorem strip290Box2_checked : strip290Box2.check 15 = true := by decide +kernel

def strip290Box3 : CountCover :=
  ⟨⟨⟨(29/84), (97/280)⟩, ⟨(40081/100000), (22847/20000)⟩, (2007/20000), (46583/50000), (37023/100000), (57961/100000), (2007/20000), (1031/12500), (3219775807313/2800000000000), ⟨(4754458463/10000000000), (4828103317/10000000000)⟩, ⟨(190563449655503/1000000000000000), (110307676483499/200000000000000)⟩⟩,
   [⟨⟨(29/84), (97/280)⟩, [strip290Cell16, strip290Cell17]⟩]⟩

theorem strip290Box3_checked : strip290Box3.check 15 = true := by decide +kernel

def strip290Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip290Box0, strip290Box0_checked⟩,
   ⟨strip290Box1, strip290Box1_checked⟩,
   ⟨strip290Box2, strip290Box2_checked⟩,
   ⟨strip290Box3, strip290Box3_checked⟩]

end Sharp.Step15.CountPlacement
