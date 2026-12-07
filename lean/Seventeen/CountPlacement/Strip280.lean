module

public import Seventeen.Cover.Strip280

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip280Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(1/3), (281/840)⟩, ⟨(-1/2), 0⟩, strip280From0.certified 0 (by decide +kernel)⟩

def strip280Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(1/3), (281/840)⟩, ⟨0, (1/8)⟩, strip280From0.certified 1 (by decide +kernel)⟩

def strip280Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(1/3), (187/560)⟩, ⟨(1/8), (5/32)⟩, strip280From0.certified 2 (by decide +kernel)⟩

def strip280Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(1/3), (187/560)⟩, ⟨(5/32), (3/16)⟩, strip280From0.certified 3 (by decide +kernel)⟩

def strip280Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(187/560), (281/840)⟩, ⟨(1/8), (3/16)⟩, strip280From0.certified 4 (by decide +kernel)⟩

def strip280Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(1/3), (281/840)⟩, ⟨(-13/16), (-3/4)⟩, strip280From0.certified 5 (by decide +kernel)⟩

def strip280Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(1/3), (281/840)⟩, ⟨(-3/4), (-1/2)⟩, strip280From0.certified 6 (by decide +kernel)⟩

def strip280Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(1/3), (281/840)⟩, ⟨(-3/4), (-1/2)⟩, strip280From0.certified 7 (by decide +kernel)⟩

def strip280Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(1/3), (281/840)⟩, ⟨(-1/2), 0⟩, strip280From0.certified 8 (by decide +kernel)⟩

def strip280Cell9 : CountRectangle :=
  ⟨9, 6, ⟨(1/3), (281/840)⟩, ⟨(-1/2), 0⟩, strip280From0.certified 9 (by decide +kernel)⟩

def strip280Cell10 : CountRectangle :=
  ⟨10, 6, ⟨(1/3), (281/840)⟩, ⟨0, (1/2)⟩, strip280From0.certified 10 (by decide +kernel)⟩

def strip280Box0 : CountCover :=
  ⟨⟨⟨(1/3), (281/840)⟩, ⟨(-171041/100000), (-18711/25000)⟩, (14827/100000), (91417/100000), (40971/100000), (629/1000), (14827/100000), (2877/25000), (9876620296783/8400000000000), ⟨(4714045207/10000000000), (1202443853/2500000000)⟩, ⟨(-205667199060973/250000000000000), (-88204499868177/250000000000000)⟩⟩,
   [⟨⟨(1/3), (187/560)⟩, [strip280Cell0, strip280Cell1, strip280Cell2, strip280Cell3, strip280Cell5, strip280Cell6]⟩,
    ⟨⟨(187/560), (281/840)⟩, [strip280Cell0, strip280Cell1, strip280Cell4, strip280Cell5, strip280Cell6]⟩]⟩

theorem strip280Box0_checked : strip280Box0.check 17 = true := by decide +kernel

def strip280Box1 : CountCover :=
  ⟨⟨⟨(1/3), (281/840)⟩, ⟨(-14969/20000), (4499/12500)⟩, (8383/50000), (90231/100000), (20703/50000), (63517/100000), (8383/50000), (81/625), (9876620296783/8400000000000), ⟨(4714045207/10000000000), (4821617813/10000000000)⟩, ⟨(-72174797042797/200000000000000), (21692458540687/125000000000000)⟩⟩,
   [⟨⟨(1/3), (281/840)⟩, [strip280Cell7, strip280Cell8]⟩]⟩

theorem strip280Box1_checked : strip280Box1.check 17 = true := by decide +kernel

def strip280Box2 : CountCover :=
  ⟨⟨⟨(1/3), (281/840)⟩, ⟨(35991/100000), (5649/5000)⟩, (2391/25000), (94389/100000), (2229/6250), (14433/25000), (2391/25000), (943/12500), (9876620296783/8400000000000), ⟨(4714045207/10000000000), (4777483781/10000000000)⟩, ⟨(169663201045137/1000000000000000), (26988005878869/50000000000000)⟩⟩,
   [⟨⟨(1/3), (281/840)⟩, [strip280Cell9, strip280Cell10]⟩]⟩

theorem strip280Box2_checked : strip280Box2.check 17 = true := by decide +kernel

def strip280Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip280Box0, strip280Box0_checked⟩,
   ⟨strip280Box1, strip280Box1_checked⟩,
   ⟨strip280Box2, strip280Box2_checked⟩]

end Sharp.Seventeen.CountPlacement
