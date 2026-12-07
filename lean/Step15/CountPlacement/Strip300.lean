module

public import Step15.Cover.Strip300

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip300Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(5/14), (43/120)⟩, ⟨(-1/2), 0⟩, strip300From0.certified 0 (by decide +kernel)⟩

def strip300Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(1789255899137487/5000000000000000), (43/120)⟩, ⟨0, (1/4)⟩, strip300From0.certified 1 (by decide +kernel)⟩

def strip300Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(5/14), (43/120)⟩, ⟨0, (1/2)⟩, strip300From0.certified 2 (by decide +kernel)⟩

def strip300Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(5/14), (43/120)⟩, ⟨(-1/2), 0⟩, strip300From0.certified 3 (by decide +kernel)⟩

def strip300Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(1789255899137487/5000000000000000), (43/120)⟩, ⟨0, (1/4)⟩, strip300From0.certified 4 (by decide +kernel)⟩

def strip300Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(5/14), (43/120)⟩, ⟨(-1/2), 0⟩, strip300From0.certified 5 (by decide +kernel)⟩

def strip300Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(5/14), (43/120)⟩, ⟨0, (1/16)⟩, strip300From0.certified 6 (by decide +kernel)⟩

def strip300Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(5/14), (601/1680)⟩, ⟨(1/16), (1/8)⟩, strip300From0.certified 7 (by decide +kernel)⟩

def strip300Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(601/1680), (43/120)⟩, ⟨(1/16), (1/8)⟩, strip300From0.certified 8 (by decide +kernel)⟩

def strip300Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(5/14), (1201/3360)⟩, ⟨(1/8), (5/32)⟩, strip300From0.certified 9 (by decide +kernel)⟩

def strip300Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(1201/3360), (601/1680)⟩, ⟨(1/8), (5/32)⟩, strip300From0.certified 10 (by decide +kernel)⟩

def strip300Cell11 : CountRectangle :=
  ⟨11, 6, ⟨(5/14), (1201/3360)⟩, ⟨(-27/32), (-13/16)⟩, strip300From0.certified 11 (by decide +kernel)⟩

def strip300Cell12 : CountRectangle :=
  ⟨12, 6, ⟨(1201/3360), (601/1680)⟩, ⟨(-27/32), (-13/16)⟩, strip300From0.certified 12 (by decide +kernel)⟩

def strip300Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(601/1680), (401/1120)⟩, ⟨(1/8), (5/32)⟩, strip300From0.certified 13 (by decide +kernel)⟩

def strip300Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(401/1120), (43/120)⟩, ⟨(1/8), (5/32)⟩, strip300From0.certified 14 (by decide +kernel)⟩

def strip300Cell15 : CountRectangle :=
  ⟨15, 6, ⟨(601/1680), (401/1120)⟩, ⟨(-27/32), (-13/16)⟩, strip300From0.certified 15 (by decide +kernel)⟩

def strip300Cell16 : CountRectangle :=
  ⟨16, 6, ⟨(401/1120), (43/120)⟩, ⟨(-27/32), (-13/16)⟩, strip300From16.certified 0 (by decide +kernel)⟩

def strip300Cell17 : CountRectangle :=
  ⟨17, 6, ⟨(5/14), (43/120)⟩, ⟨(-13/16), (-3/4)⟩, strip300From16.certified 1 (by decide +kernel)⟩

def strip300Cell18 : CountRectangle :=
  ⟨18, 6, ⟨(5/14), (43/120)⟩, ⟨(-3/4), (-1/2)⟩, strip300From16.certified 2 (by decide +kernel)⟩

def strip300Cell19 : CountRectangle :=
  ⟨19, 6, ⟨(5/14), (43/120)⟩, ⟨(-1/2), 0⟩, strip300From16.certified 3 (by decide +kernel)⟩

def strip300Cell20 : CountRectangle :=
  ⟨20, 6, ⟨(5/14), (43/120)⟩, ⟨(-1/2), 0⟩, strip300From16.certified 4 (by decide +kernel)⟩

def strip300Box0 : CountCover :=
  ⟨⟨⟨(5/14), (43/120)⟩, ⟨(-150223/100000), (-76753/100000)⟩, (12399/100000), (45723/50000), (19701/50000), (11791/20000), (12399/100000), (2637/25000), (675862503599/600000000000), ⟨(4791574237/10000000000), (97610769/200000000)⟩, ⟨(-14663382551487/20000000000000), (-367767697412461/1000000000000000)⟩⟩,
   [⟨⟨(5/14), (1789255899137487/5000000000000000)⟩, [strip300Cell0]⟩,
    ⟨⟨(1789255899137487/5000000000000000), (43/120)⟩, [strip300Cell0, strip300Cell1]⟩]⟩

theorem strip300Box0_checked : strip300Box0.check 15 = true := by decide +kernel

def strip300Box1 : CountCover :=
  ⟨⟨⟨(5/14), (43/120)⟩, ⟨(-96967/50000), (-76753/100000)⟩, (23503/100000), (84067/100000), (55081/100000), (78621/100000), (23503/100000), (4171/20000), (12961/9600), ⟨(4791574237/10000000000), (4955796831/10000000000)⟩, ⟨(-480548751311577/500000000000000), (-367767697412461/1000000000000000)⟩⟩,
   [⟨⟨(5/14), (1789255899137487/5000000000000000)⟩, [strip300Cell2, strip300Cell3]⟩,
    ⟨⟨(1789255899137487/5000000000000000), (43/120)⟩, [strip300Cell2, strip300Cell3, strip300Cell4]⟩]⟩

theorem strip300Box1_checked : strip300Box1.check 15 = true := by decide +kernel

def strip300Box2 : CountCover :=
  ⟨⟨⟨(5/14), (43/120)⟩, ⟨(-38377/50000), (40427/100000)⟩, (15271/100000), (89481/100000), (20669/50000), (30777/50000), (15271/100000), (12903/100000), (675862503599/600000000000), ⟨(4791574237/10000000000), (306257157/625000000)⟩, ⟨(-11753230914189/31250000000000), (12381058086039/62500000000000)⟩⟩,
   [⟨⟨(5/14), (1201/3360)⟩, [strip300Cell5, strip300Cell6, strip300Cell7, strip300Cell9, strip300Cell11, strip300Cell17, strip300Cell18, strip300Cell19]⟩,
    ⟨⟨(1201/3360), (601/1680)⟩, [strip300Cell5, strip300Cell6, strip300Cell7, strip300Cell10, strip300Cell12, strip300Cell17, strip300Cell18, strip300Cell19]⟩,
    ⟨⟨(601/1680), (401/1120)⟩, [strip300Cell5, strip300Cell6, strip300Cell8, strip300Cell13, strip300Cell15, strip300Cell17, strip300Cell18, strip300Cell19]⟩,
    ⟨⟨(401/1120), (43/120)⟩, [strip300Cell5, strip300Cell6, strip300Cell8, strip300Cell14, strip300Cell16, strip300Cell17, strip300Cell18, strip300Cell19]⟩]⟩

theorem strip300Box2_checked : strip300Box2.check 15 = true := by decide +kernel

def strip300Box3 : CountCover :=
  ⟨⟨⟨(5/14), (43/120)⟩, ⟨(20213/50000), (5363/5000)⟩, (4291/50000), (93987/100000), (35297/100000), (27337/50000), (4291/50000), (231/3125), (675862503599/600000000000), ⟨(4791574237/10000000000), (2427199461/5000000000)⟩, ⟨(96852090052481/500000000000000), (13017070709343/25000000000000)⟩⟩,
   [⟨⟨(5/14), (43/120)⟩, [strip300Cell20]⟩]⟩

theorem strip300Box3_checked : strip300Box3.check 15 = true := by decide +kernel

def strip300Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip300Box0, strip300Box0_checked⟩,
   ⟨strip300Box1, strip300Box1_checked⟩,
   ⟨strip300Box2, strip300Box2_checked⟩,
   ⟨strip300Box3, strip300Box3_checked⟩]

end Sharp.Step15.CountPlacement
