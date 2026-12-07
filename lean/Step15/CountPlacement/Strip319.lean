module

public import Step15.Cover.Strip319

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip319Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(319/840), (8/21)⟩, ⟨(-1/2), 0⟩, strip319From0.certified 0 (by decide +kernel)⟩

def strip319Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(319/840), (8/21)⟩, ⟨0, (1/8)⟩, strip319From0.certified 1 (by decide +kernel)⟩

def strip319Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(319/840), (213/560)⟩, ⟨(1/8), (3/16)⟩, strip319From0.certified 2 (by decide +kernel)⟩

def strip319Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(213/560), (8/21)⟩, ⟨(1/8), (3/16)⟩, strip319From0.certified 3 (by decide +kernel)⟩

def strip319Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(319/840), (8/21)⟩, ⟨(3/16), (1/4)⟩, strip319From0.certified 4 (by decide +kernel)⟩

def strip319Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(319/840), (8/21)⟩, ⟨(1/4), (1/2)⟩, strip319From0.certified 5 (by decide +kernel)⟩

def strip319Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(319/840), (8/21)⟩, ⟨(1/4), (1/2)⟩, strip319From0.certified 6 (by decide +kernel)⟩

def strip319Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(319/840), (8/21)⟩, ⟨(-1/2), 0⟩, strip319From0.certified 7 (by decide +kernel)⟩

def strip319Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(319/840), (8/21)⟩, ⟨(-1/2), 0⟩, strip319From0.certified 8 (by decide +kernel)⟩

def strip319Cell9 : CountRectangle :=
  ⟨9, 6, ⟨(319/840), (8/21)⟩, ⟨0, (1/2)⟩, strip319From0.certified 9 (by decide +kernel)⟩

def strip319Box0 : CountCover :=
  ⟨⟨⟨(319/840), (8/21)⟩, ⟨(-41731/25000), (-38197/50000)⟩, (13327/100000), (5667/6250), (42017/100000), (59311/100000), (13327/100000), (12273/100000), (76158432473/70000000000), ⟨(4853275187/10000000000), (61835509/125000000)⟩, ⟨(-2580457626079/3125000000000), (-185380552317839/500000000000000)⟩⟩,
   [⟨⟨(319/840), (213/560)⟩, [strip319Cell0, strip319Cell1, strip319Cell2, strip319Cell4, strip319Cell5]⟩,
    ⟨⟨(213/560), (8/21)⟩, [strip319Cell0, strip319Cell1, strip319Cell3, strip319Cell4, strip319Cell5]⟩]⟩

theorem strip319Box0_checked : strip319Box0.check 15 = true := by decide +kernel

def strip319Box1 : CountCover :=
  ⟨⟨⟨(319/840), (8/21)⟩, ⟨(-15279/20000), (20333/50000)⟩, (2287/20000), (5733/6250), (37417/100000), (27239/50000), (2287/20000), (10549/100000), (76158432473/70000000000), ⟨(4853275187/10000000000), (1233518843/2500000000)⟩, ⟨(-18846934402197/50000000000000), (25081138634719/125000000000000)⟩⟩,
   [⟨⟨(319/840), (8/21)⟩, [strip319Cell6, strip319Cell7]⟩]⟩

theorem strip319Box1_checked : strip319Box1.check 15 = true := by decide +kernel

def strip319Box2 : CountCover :=
  ⟨⟨⟨(319/840), (8/21)⟩, ⟨(8133/20000), (12037/12500)⟩, (6477/100000), (9523/10000), (33083/100000), (24721/50000), (6477/100000), (1509/25000), (76158432473/70000000000), ⟨(4853275187/10000000000), (2450232971/5000000000)⟩, ⟨(39471687095871/200000000000000), (29493454271927/62500000000000)⟩⟩,
   [⟨⟨(319/840), (8/21)⟩, [strip319Cell8, strip319Cell9]⟩]⟩

theorem strip319Box2_checked : strip319Box2.check 15 = true := by decide +kernel

def strip319Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip319Box0, strip319Box0_checked⟩,
   ⟨strip319Box1, strip319Box1_checked⟩,
   ⟨strip319Box2, strip319Box2_checked⟩]

end Sharp.Step15.CountPlacement
