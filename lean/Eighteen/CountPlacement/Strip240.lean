module

public import Eighteen.Cover.Strip240

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip240Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(2/7), (241/840)⟩, ⟨(-3/4), (-1/2)⟩, strip240From0.certified 0 (by decide +kernel)⟩

def strip240Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(2/7), (241/840)⟩, ⟨(-1/2), (-3/8)⟩, strip240From0.certified 1 (by decide +kernel)⟩

def strip240Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(2/7), (481/1680)⟩, ⟨(-3/8), (-5/16)⟩, strip240From0.certified 2 (by decide +kernel)⟩

def strip240Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(481/1680), (241/840)⟩, ⟨(-3/8), (-5/16)⟩, strip240From0.certified 3 (by decide +kernel)⟩

def strip240Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(2/7), (241/840)⟩, ⟨(-5/16), (-1/4)⟩, strip240From0.certified 4 (by decide +kernel)⟩

def strip240Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(2/7), (241/840)⟩, ⟨(-1/4), 0⟩, strip240From0.certified 5 (by decide +kernel)⟩

def strip240Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(2/7), (241/840)⟩, ⟨(-1/2), 0⟩, strip240From0.certified 6 (by decide +kernel)⟩

def strip240Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(2/7), (241/840)⟩, ⟨0, (1/4)⟩, strip240From0.certified 7 (by decide +kernel)⟩

def strip240Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(2/7), (241/840)⟩, ⟨(1/4), (1/2)⟩, strip240From0.certified 8 (by decide +kernel)⟩

def strip240Cell9 : CountRectangle :=
  ⟨9, 6, ⟨(2/7), (241/840)⟩, ⟨(-3/4), (-1/2)⟩, strip240From0.certified 9 (by decide +kernel)⟩

def strip240Cell10 : CountRectangle :=
  ⟨10, 6, ⟨(2/7), (241/840)⟩, ⟨(-1/2), 0⟩, strip240From0.certified 10 (by decide +kernel)⟩

def strip240Box0 : CountCover :=
  ⟨⟨⟨(2/7), (241/840)⟩, ⟨(-36849/20000), (-75957/100000)⟩, (23673/100000), (44061/50000), (101/200), (76229/100000), (23673/100000), (593/4000), (886885762212525885081199564590669710238853729053782214116287/690919412675961816988748229113108400664254345058912500000000), ⟨(2258769757/5000000000), (4666284241/10000000000)⟩, ⟨(-171947907996609/200000000000000), (-171569374432449/500000000000000)⟩⟩,
   [⟨⟨(2/7), (481/1680)⟩, [strip240Cell0, strip240Cell1, strip240Cell2, strip240Cell4, strip240Cell5]⟩,
    ⟨⟨(481/1680), (241/840)⟩, [strip240Cell0, strip240Cell1, strip240Cell3, strip240Cell4, strip240Cell5]⟩]⟩

theorem strip240Box0_checked : strip240Box0.check 18 = true := by decide +kernel

def strip240Box1 : CountCover :=
  ⟨⟨⟨(2/7), (241/840)⟩, ⟨(-37979/50000), (3233/10000)⟩, (17131/100000), (9141/10000), (10963/25000), (68843/100000), (17131/100000), (10899/100000), (546941376000536467538796270418176547406767207250533623093403/422746185301641554180618836449447501600833569779337500000000), ⟨(2258769757/5000000000), (578397087/1250000000)⟩, ⟨(-21966942967173/62500000000000), (1869957782271/12500000000000)⟩⟩,
   [⟨⟨(2/7), (241/840)⟩, [strip240Cell6, strip240Cell7, strip240Cell8]⟩]⟩

theorem strip240Box1_checked : strip240Box1.check 18 = true := by decide +kernel

def strip240Box2 : CountCover :=
  ⟨⟨⟨(2/7), (241/840)⟩, ⟨(32329/100000), (166751/100000)⟩, (18977/100000), (45327/50000), (4997/10000), (37613/50000), (18977/100000), (1209/10000), (1950291724921292525773573176231211859078617393661/1518823780323096931457304984392413052596875000000), ⟨(2258769757/5000000000), (4638245329/10000000000)⟩, ⟨(73023767474053/500000000000000), (773432046856079/1000000000000000)⟩⟩,
   [⟨⟨(2/7), (241/840)⟩, [strip240Cell9, strip240Cell10]⟩]⟩

theorem strip240Box2_checked : strip240Box2.check 18 = true := by decide +kernel

def strip240Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip240Box0, strip240Box0_checked⟩,
   ⟨strip240Box1, strip240Box1_checked⟩,
   ⟨strip240Box2, strip240Box2_checked⟩]

end Sharp.Eighteen.CountPlacement
