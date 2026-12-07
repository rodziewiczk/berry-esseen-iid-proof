module

public import Seventeen.Cover.Strip266

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip266Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(19/60), (89/280)⟩, ⟨(-1/2), 0⟩, strip266From0.certified 0 (by decide +kernel)⟩

def strip266Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(19/60), (89/280)⟩, ⟨0, (1/4)⟩, strip266From0.certified 1 (by decide +kernel)⟩

def strip266Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(19/60), (89/280)⟩, ⟨0, (1/16)⟩, strip266From0.certified 2 (by decide +kernel)⟩

def strip266Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(19/60), (533/1680)⟩, ⟨(1/16), (1/8)⟩, strip266From0.certified 3 (by decide +kernel)⟩

def strip266Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(533/1680), (89/280)⟩, ⟨(1/16), (1/8)⟩, strip266From0.certified 4 (by decide +kernel)⟩

def strip266Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(19/60), (71/224)⟩, ⟨(1/8), (5/32)⟩, strip266From0.certified 5 (by decide +kernel)⟩

def strip266Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(71/224), (533/1680)⟩, ⟨(1/8), (5/32)⟩, strip266From0.certified 6 (by decide +kernel)⟩

def strip266Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(19/60), (71/224)⟩, ⟨(5/32), (3/16)⟩, strip266From0.certified 7 (by decide +kernel)⟩

def strip266Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(71/224), (533/1680)⟩, ⟨(5/32), (3/16)⟩, strip266From0.certified 8 (by decide +kernel)⟩

def strip266Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(533/1680), (1067/3360)⟩, ⟨(1/8), (5/32)⟩, strip266From0.certified 9 (by decide +kernel)⟩

def strip266Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(1067/3360), (89/280)⟩, ⟨(1/8), (5/32)⟩, strip266From0.certified 10 (by decide +kernel)⟩

def strip266Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(533/1680), (1067/3360)⟩, ⟨(5/32), (3/16)⟩, strip266From0.certified 11 (by decide +kernel)⟩

def strip266Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(1067/3360), (89/280)⟩, ⟨(5/32), (3/16)⟩, strip266From0.certified 12 (by decide +kernel)⟩

def strip266Cell13 : CountRectangle :=
  ⟨13, 6, ⟨(19/60), (89/280)⟩, ⟨(-13/16), (-3/4)⟩, strip266From0.certified 13 (by decide +kernel)⟩

def strip266Cell14 : CountRectangle :=
  ⟨14, 6, ⟨(19/60), (89/280)⟩, ⟨(-3/4), (-1/2)⟩, strip266From0.certified 14 (by decide +kernel)⟩

def strip266Cell15 : CountRectangle :=
  ⟨15, 6, ⟨(19/60), (89/280)⟩, ⟨(-1/2), 0⟩, strip266From0.certified 15 (by decide +kernel)⟩

def strip266Cell16 : CountRectangle :=
  ⟨16, 6, ⟨(19/60), (89/280)⟩, ⟨(-1/2), 0⟩, strip266From16.certified 0 (by decide +kernel)⟩

def strip266Cell17 : CountRectangle :=
  ⟨17, 6, ⟨(19/60), (89/280)⟩, ⟨0, (1/2)⟩, strip266From16.certified 1 (by decide +kernel)⟩

def strip266Box0 : CountCover :=
  ⟨⟨⟨(19/60), (89/280)⟩, ⟨(-78461/50000), (-18817/25000)⟩, (2673/20000), (92439/100000), (9961/25000), (1269/2000), (2673/20000), (2443/25000), (1702789054383/1400000000000), ⟨(581470239/1250000000), (4740102787/10000000000)⟩, ⟨(-371913204770807/500000000000000), (-10941525487263/31250000000000)⟩⟩,
   [⟨⟨(19/60), (89/280)⟩, [strip266Cell0, strip266Cell1]⟩]⟩

theorem strip266Box0_checked : strip266Box0.check 17 = true := by decide +kernel

def strip266Box1 : CountCover :=
  ⟨⟨⟨(19/60), (89/280)⟩, ⟨(-75269/100000), (35709/100000)⟩, (16497/100000), (3627/4000), (10469/25000), (16327/25000), (16497/100000), (11947/100000), (27603087783297252120151784262601548285753623758273563540764697/22711454340119150418625032694380425286397229832697600000000000), ⟨(581470239/1250000000), (2379748397/5000000000)⟩, ⟨(-179121282093793/500000000000000), (84978435508473/500000000000000)⟩⟩,
   [⟨⟨(19/60), (71/224)⟩, [strip266Cell2, strip266Cell3, strip266Cell5, strip266Cell7, strip266Cell13, strip266Cell14, strip266Cell15]⟩,
    ⟨⟨(71/224), (533/1680)⟩, [strip266Cell2, strip266Cell3, strip266Cell6, strip266Cell8, strip266Cell13, strip266Cell14, strip266Cell15]⟩,
    ⟨⟨(533/1680), (1067/3360)⟩, [strip266Cell2, strip266Cell4, strip266Cell9, strip266Cell11, strip266Cell13, strip266Cell14, strip266Cell15]⟩,
    ⟨⟨(1067/3360), (89/280)⟩, [strip266Cell2, strip266Cell4, strip266Cell10, strip266Cell12, strip266Cell13, strip266Cell14, strip266Cell15]⟩]⟩

theorem strip266Box1_checked : strip266Box1.check 17 = true := by decide +kernel

def strip266Box2 : CountCover :=
  ⟨⟨⟨(19/60), (89/280)⟩, ⟨(8927/25000), (146687/100000)⟩, (2041/12500), (91033/100000), (45681/100000), (69231/100000), (2041/12500), (11861/100000), (34049962931711287684486731142886280102015807575518673/28080727665694361562711004265219388488238400000000000), ⟨(581470239/1250000000), (4758452327/10000000000)⟩, ⟨(5190784823553/31250000000000), (698003096490649/1000000000000000)⟩⟩,
   [⟨⟨(19/60), (89/280)⟩, [strip266Cell16, strip266Cell17]⟩]⟩

theorem strip266Box2_checked : strip266Box2.check 17 = true := by decide +kernel

def strip266Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip266Box0, strip266Box0_checked⟩,
   ⟨strip266Box1, strip266Box1_checked⟩,
   ⟨strip266Box2, strip266Box2_checked⟩]

end Sharp.Seventeen.CountPlacement
