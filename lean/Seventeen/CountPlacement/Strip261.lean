module

public import Seventeen.Cover.Strip261

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip261Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(87/280), (131/420)⟩, ⟨(-1/2), 0⟩, strip261From0.certified 0 (by decide +kernel)⟩

def strip261Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(87/280), (131/420)⟩, ⟨(-1/2), 0⟩, strip261From0.certified 1 (by decide +kernel)⟩

def strip261Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(87/280), (131/420)⟩, ⟨0, (1/16)⟩, strip261From0.certified 2 (by decide +kernel)⟩

def strip261Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(87/280), (523/1680)⟩, ⟨(1/16), (1/8)⟩, strip261From0.certified 3 (by decide +kernel)⟩

def strip261Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(523/1680), (131/420)⟩, ⟨(1/16), (1/8)⟩, strip261From0.certified 4 (by decide +kernel)⟩

def strip261Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(87/280), (523/1680)⟩, ⟨(1/8), (3/16)⟩, strip261From0.certified 5 (by decide +kernel)⟩

def strip261Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(523/1680), (349/1120)⟩, ⟨(1/8), (5/32)⟩, strip261From0.certified 6 (by decide +kernel)⟩

def strip261Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(349/1120), (131/420)⟩, ⟨(1/8), (5/32)⟩, strip261From0.certified 7 (by decide +kernel)⟩

def strip261Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(523/1680), (349/1120)⟩, ⟨(5/32), (3/16)⟩, strip261From0.certified 8 (by decide +kernel)⟩

def strip261Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(349/1120), (131/420)⟩, ⟨(5/32), (3/16)⟩, strip261From0.certified 9 (by decide +kernel)⟩

def strip261Cell10 : CountRectangle :=
  ⟨10, 6, ⟨(87/280), (131/420)⟩, ⟨(-13/16), (-3/4)⟩, strip261From0.certified 10 (by decide +kernel)⟩

def strip261Cell11 : CountRectangle :=
  ⟨11, 6, ⟨(87/280), (131/420)⟩, ⟨(-3/4), (-1/2)⟩, strip261From0.certified 11 (by decide +kernel)⟩

def strip261Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(87/280), (131/420)⟩, ⟨0, (1/2)⟩, strip261From0.certified 12 (by decide +kernel)⟩

def strip261Cell13 : CountRectangle :=
  ⟨13, 6, ⟨(87/280), (131/420)⟩, ⟨(-1/2), 0⟩, strip261From0.certified 13 (by decide +kernel)⟩

def strip261Box0 : CountCover :=
  ⟨⟨⟨(87/280), (131/420)⟩, ⟨(-19999/12500), (-75583/100000)⟩, (7161/50000), (92011/100000), (10269/25000), (65217/100000), (7161/50000), (5091/50000), (27205049714685424256232249349744209122775523766141467/22109847926383103586020527817310745637962050000000000), ⟨(925572079/2000000000), (1180690707/2500000000)⟩, ⟨(-23612633449293/31250000000000), (-69957514447057/200000000000000)⟩⟩,
   [⟨⟨(87/280), (131/420)⟩, [strip261Cell0]⟩]⟩

theorem strip261Box0_checked : strip261Box0.check 17 = true := by decide +kernel

def strip261Box1 : CountCover :=
  ⟨⟨⟨(87/280), (131/420)⟩, ⟨(-2362/3125), (35499/100000)⟩, (17189/100000), (45197/50000), (21499/50000), (66761/100000), (17189/100000), (12217/100000), (24903070235784124164621657892462034665306769051034365603289893/20260768759873678681196936055744248893608583329796950000000000), ⟨(925572079/2000000000), (1185145977/2500000000)⟩, ⟨(-1399657398837/3906250000000), (42071497037523/250000000000000)⟩⟩,
   [⟨⟨(87/280), (523/1680)⟩, [strip261Cell1, strip261Cell2, strip261Cell3, strip261Cell5, strip261Cell10, strip261Cell11]⟩,
    ⟨⟨(523/1680), (349/1120)⟩, [strip261Cell1, strip261Cell2, strip261Cell4, strip261Cell6, strip261Cell8, strip261Cell10, strip261Cell11]⟩,
    ⟨⟨(349/1120), (131/420)⟩, [strip261Cell1, strip261Cell2, strip261Cell4, strip261Cell7, strip261Cell9, strip261Cell10, strip261Cell11]⟩]⟩

theorem strip261Box1_checked : strip261Box1.check 17 = true := by decide +kernel

def strip261Box2 : CountCover :=
  ⟨⟨⟨(87/280), (131/420)⟩, ⟨(17749/50000), (119483/100000)⟩, (2113/20000), (94019/100000), (37091/100000), (123/200), (2113/20000), (477/6250), (161702705569/131250000000), ⟨(925572079/2000000000), (4699307261/10000000000)⟩, ⟨(16427978830171/100000000000000), (561487329466063/1000000000000000)⟩⟩,
   [⟨⟨(87/280), (131/420)⟩, [strip261Cell12, strip261Cell13]⟩]⟩

theorem strip261Box2_checked : strip261Box2.check 17 = true := by decide +kernel

def strip261Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip261Box0, strip261Box0_checked⟩,
   ⟨strip261Box1, strip261Box1_checked⟩,
   ⟨strip261Box2, strip261Box2_checked⟩]

end Sharp.Seventeen.CountPlacement
