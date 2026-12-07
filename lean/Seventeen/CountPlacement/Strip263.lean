module

public import Seventeen.Cover.Strip263

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip263Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(263/840), (11/35)⟩, ⟨(-1/2), 0⟩, strip263From0.certified 0 (by decide +kernel)⟩

def strip263Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(263/840), (11/35)⟩, ⟨(-1/2), 0⟩, strip263From0.certified 1 (by decide +kernel)⟩

def strip263Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(263/840), (11/35)⟩, ⟨0, (1/16)⟩, strip263From0.certified 2 (by decide +kernel)⟩

def strip263Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(263/840), (527/1680)⟩, ⟨(1/16), (1/8)⟩, strip263From0.certified 3 (by decide +kernel)⟩

def strip263Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(527/1680), (11/35)⟩, ⟨(1/16), (1/8)⟩, strip263From0.certified 4 (by decide +kernel)⟩

def strip263Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(263/840), (351/1120)⟩, ⟨(1/8), (5/32)⟩, strip263From0.certified 5 (by decide +kernel)⟩

def strip263Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(351/1120), (527/1680)⟩, ⟨(1/8), (5/32)⟩, strip263From0.certified 6 (by decide +kernel)⟩

def strip263Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(263/840), (351/1120)⟩, ⟨(5/32), (3/16)⟩, strip263From0.certified 7 (by decide +kernel)⟩

def strip263Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(351/1120), (527/1680)⟩, ⟨(5/32), (3/16)⟩, strip263From0.certified 8 (by decide +kernel)⟩

def strip263Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(527/1680), (211/672)⟩, ⟨(1/8), (5/32)⟩, strip263From0.certified 9 (by decide +kernel)⟩

def strip263Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(211/672), (11/35)⟩, ⟨(1/8), (5/32)⟩, strip263From0.certified 10 (by decide +kernel)⟩

def strip263Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(527/1680), (211/672)⟩, ⟨(5/32), (3/16)⟩, strip263From0.certified 11 (by decide +kernel)⟩

def strip263Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(211/672), (11/35)⟩, ⟨(5/32), (3/16)⟩, strip263From0.certified 12 (by decide +kernel)⟩

def strip263Cell13 : CountRectangle :=
  ⟨13, 6, ⟨(263/840), (11/35)⟩, ⟨(-13/16), (-3/4)⟩, strip263From0.certified 13 (by decide +kernel)⟩

def strip263Cell14 : CountRectangle :=
  ⟨14, 6, ⟨(263/840), (11/35)⟩, ⟨(-3/4), (-1/2)⟩, strip263From0.certified 14 (by decide +kernel)⟩

def strip263Cell15 : CountRectangle :=
  ⟨15, 6, ⟨(313617767132387/1000000000000000), (11/35)⟩, ⟨(-1/2), 0⟩, strip263From0.certified 15 (by decide +kernel)⟩

def strip263Cell16 : CountRectangle :=
  ⟨16, 6, ⟨(263/840), (533537705004743/1700000000000000)⟩, ⟨(-5/8), (-1/2)⟩, strip263From16.certified 0 (by decide +kernel)⟩

def strip263Cell17 : CountRectangle :=
  ⟨17, 6, ⟨(263/840), (11/35)⟩, ⟨(-1/2), (-3/8)⟩, strip263From16.certified 1 (by decide +kernel)⟩

def strip263Cell18 : CountRectangle :=
  ⟨18, 6, ⟨(263/840), (11/35)⟩, ⟨(-3/8), (-5/16)⟩, strip263From16.certified 2 (by decide +kernel)⟩

def strip263Cell19 : CountRectangle :=
  ⟨19, 6, ⟨(263/840), (527/1680)⟩, ⟨(-5/16), (-1/4)⟩, strip263From16.certified 3 (by decide +kernel)⟩

def strip263Cell20 : CountRectangle :=
  ⟨20, 6, ⟨(527/1680), (11/35)⟩, ⟨(-5/16), (-1/4)⟩, strip263From16.certified 4 (by decide +kernel)⟩

def strip263Cell21 : CountRectangle :=
  ⟨21, 6, ⟨(263/840), (527/1680)⟩, ⟨(-1/4), (-7/32)⟩, strip263From16.certified 5 (by decide +kernel)⟩

def strip263Cell22 : CountRectangle :=
  ⟨22, 6, ⟨(263/840), (527/1680)⟩, ⟨(-7/32), (-3/16)⟩, strip263From16.certified 6 (by decide +kernel)⟩

def strip263Cell23 : CountRectangle :=
  ⟨23, 6, ⟨(527/1680), (11/35)⟩, ⟨(-1/4), (-7/32)⟩, strip263From16.certified 7 (by decide +kernel)⟩

def strip263Cell24 : CountRectangle :=
  ⟨24, 6, ⟨(527/1680), (211/672)⟩, ⟨(-7/32), (-3/16)⟩, strip263From16.certified 8 (by decide +kernel)⟩

def strip263Cell25 : CountRectangle :=
  ⟨25, 6, ⟨(211/672), (11/35)⟩, ⟨(-7/32), (-3/16)⟩, strip263From16.certified 9 (by decide +kernel)⟩

def strip263Cell26 : CountRectangle :=
  ⟨26, 6, ⟨(263/840), (11/35)⟩, ⟨(-3/16), (-1/8)⟩, strip263From16.certified 10 (by decide +kernel)⟩

def strip263Cell27 : CountRectangle :=
  ⟨27, 6, ⟨(263/840), (11/35)⟩, ⟨(-1/8), 0⟩, strip263From16.certified 11 (by decide +kernel)⟩

def strip263Cell28 : CountRectangle :=
  ⟨28, 6, ⟨(263/840), (11/35)⟩, ⟨0, (1/2)⟩, strip263From16.certified 12 (by decide +kernel)⟩

def strip263Box0 : CountCover :=
  ⟨⟨⟨(263/840), (11/35)⟩, ⟨(-78461/50000), (-75583/100000)⟩, (3331/25000), (46257/50000), (19983/50000), (31959/50000), (3331/25000), (12/125), (56101256080222013614523885594029765544010064730457/45782821172906135808325937162701347750313281250000), ⟨(927505493/2000000000), (189038769/400000000)⟩, ⟨(-14832170854509/20000000000000), (-70103647677419/200000000000000)⟩⟩,
   [⟨⟨(263/840), (11/35)⟩, [strip263Cell0]⟩]⟩

theorem strip263Box0_checked : strip263Box0.check 17 = true := by decide +kernel

def strip263Box1 : CountCover :=
  ⟨⟨⟨(263/840), (11/35)⟩, ⟨(-2362/3125), (35499/100000)⟩, (16639/100000), (90659/100000), (264/625), (16479/25000), (16639/100000), (2977/25000), (21870804020739401691342391146581163083818077273650372752167/17873769611638950175308609929241317429151617329485156250000), ⟨(927505493/2000000000), (4746555079/10000000000)⟩, ⟨(-5605681548299/15625000000000), (168497958749421/1000000000000000)⟩⟩,
   [⟨⟨(263/840), (351/1120)⟩, [strip263Cell1, strip263Cell2, strip263Cell3, strip263Cell5, strip263Cell7, strip263Cell13, strip263Cell14]⟩,
    ⟨⟨(351/1120), (313617767132387/1000000000000000)⟩, [strip263Cell1, strip263Cell2, strip263Cell3, strip263Cell6, strip263Cell8, strip263Cell13, strip263Cell14]⟩,
    ⟨⟨(313617767132387/1000000000000000), (527/1680)⟩, [strip263Cell1, strip263Cell2, strip263Cell3, strip263Cell6, strip263Cell8, strip263Cell13, strip263Cell14, strip263Cell15]⟩,
    ⟨⟨(527/1680), (211/672)⟩, [strip263Cell1, strip263Cell2, strip263Cell4, strip263Cell9, strip263Cell11, strip263Cell13, strip263Cell14, strip263Cell15]⟩,
    ⟨⟨(211/672), (11/35)⟩, [strip263Cell1, strip263Cell2, strip263Cell4, strip263Cell10, strip263Cell12, strip263Cell13, strip263Cell14, strip263Cell15]⟩]⟩

theorem strip263Box1_checked : strip263Box1.check 17 = true := by decide +kernel

def strip263Box2 : CountCover :=
  ⟨⟨⟨(263/840), (11/35)⟩, ⟨(17749/50000), (73291/50000)⟩, (6779/25000), (16899/20000), (5641/10000), (2033/2500), (6779/25000), (2413/12500), (39267904701359125046634301836621377716850536967/32467223326271217409304183479621563136250000000), ⟨(927505493/2000000000), (4811037231/10000000000)⟩, ⟨(16462294995257/100000000000000), (352605729697221/500000000000000)⟩⟩,
   [⟨⟨(263/840), (527/1680)⟩, [strip263Cell16, strip263Cell17, strip263Cell18, strip263Cell19, strip263Cell21, strip263Cell22, strip263Cell26, strip263Cell27, strip263Cell28]⟩,
    ⟨⟨(527/1680), (533537705004743/1700000000000000)⟩, [strip263Cell16, strip263Cell17, strip263Cell18, strip263Cell20, strip263Cell23, strip263Cell24, strip263Cell26, strip263Cell27, strip263Cell28]⟩,
    ⟨⟨(533537705004743/1700000000000000), (211/672)⟩, [strip263Cell17, strip263Cell18, strip263Cell20, strip263Cell23, strip263Cell24, strip263Cell26, strip263Cell27, strip263Cell28]⟩,
    ⟨⟨(211/672), (11/35)⟩, [strip263Cell17, strip263Cell18, strip263Cell20, strip263Cell23, strip263Cell25, strip263Cell26, strip263Cell27, strip263Cell28]⟩]⟩

theorem strip263Box2_checked : strip263Box2.check 17 = true := by decide +kernel

def strip263Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip263Box0, strip263Box0_checked⟩,
   ⟨strip263Box1, strip263Box1_checked⟩,
   ⟨strip263Box2, strip263Box2_checked⟩]

end Sharp.Seventeen.CountPlacement
