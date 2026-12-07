module

public import Step15.Cover.Strip309

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip309Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(103/280), (31/84)⟩, ⟨(-1/2), 0⟩, strip309From0.certified 0 (by decide +kernel)⟩

def strip309Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(103/280), (31/84)⟩, ⟨0, (1/2)⟩, strip309From0.certified 1 (by decide +kernel)⟩

def strip309Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(103/280), (31/84)⟩, ⟨(1/8), (1/4)⟩, strip309From0.certified 2 (by decide +kernel)⟩

def strip309Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(103/280), (31/84)⟩, ⟨(1/4), (1/2)⟩, strip309From0.certified 3 (by decide +kernel)⟩

def strip309Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(103/280), (31/84)⟩, ⟨(-1/2), 0⟩, strip309From0.certified 4 (by decide +kernel)⟩

def strip309Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(103/280), (31/84)⟩, ⟨(-1/2), 0⟩, strip309From0.certified 5 (by decide +kernel)⟩

def strip309Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(103/280), (31/84)⟩, ⟨0, (1/2)⟩, strip309From0.certified 6 (by decide +kernel)⟩

def strip309Box0 : CountCover :=
  ⟨⟨⟨(103/280), (31/84)⟩, ⟨(-144179/100000), (-76753/100000)⟩, (9499/100000), (93269/100000), (36429/100000), (54139/100000), (9499/100000), (527/6250), (93008484613/84000000000), ⟨(1205555539/2500000000), (4890645567/10000000000)⟩, ⟨(-705128387204493/1000000000000000), (-92530004284867/250000000000000)⟩⟩,
   [⟨⟨(103/280), (31/84)⟩, [strip309Cell0, strip309Cell1]⟩]⟩

theorem strip309Box0_checked : strip309Box0.check 15 = true := by decide +kernel

def strip309Box1 : CountCover :=
  ⟨⟨⟨(103/280), (31/84)⟩, ⟨(-38377/50000), (40427/100000)⟩, (3319/25000), (90629/100000), (4911/12500), (58069/100000), (3319/25000), (5867/50000), (93008484613/84000000000), ⟨(1205555539/2500000000), (614540149/1250000000)⟩, ⟨(-23584207298173/62500000000000), (24844014603623/125000000000000)⟩⟩,
   [⟨⟨(103/280), (31/84)⟩, [strip309Cell2, strip309Cell3, strip309Cell4]⟩]⟩

theorem strip309Box1_checked : strip309Box1.check 15 = true := by decide +kernel

def strip309Box2 : CountCover :=
  ⟨⟨⟨(103/280), (31/84)⟩, ⟨(20213/50000), (12733/12500)⟩, (3767/50000), (2956/3125), (4263/12500), (52001/100000), (3767/50000), (6743/100000), (93008484613/84000000000), ⟨(1205555539/2500000000), (609654283/1250000000)⟩, ⟨(24367894109807/125000000000000), (7762727985439/15625000000000)⟩⟩,
   [⟨⟨(103/280), (31/84)⟩, [strip309Cell5, strip309Cell6]⟩]⟩

theorem strip309Box2_checked : strip309Box2.check 15 = true := by decide +kernel

def strip309Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip309Box0, strip309Box0_checked⟩,
   ⟨strip309Box1, strip309Box1_checked⟩,
   ⟨strip309Box2, strip309Box2_checked⟩]

end Sharp.Step15.CountPlacement
