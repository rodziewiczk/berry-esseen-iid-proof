module

public import Step15.Cover.Strip356

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip356Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(89/210), (17/40)⟩, ⟨(-1/2), 0⟩, strip356From0.certified 0 (by decide +kernel)⟩

def strip356Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(89/210), (17/40)⟩, ⟨0, (1/2)⟩, strip356From0.certified 1 (by decide +kernel)⟩

def strip356Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(89/210), (17/40)⟩, ⟨(-1/2), 0⟩, strip356From0.certified 2 (by decide +kernel)⟩

def strip356Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(89/210), (17/40)⟩, ⟨(-1/2), 0⟩, strip356From0.certified 3 (by decide +kernel)⟩

def strip356Box0 : CountCover :=
  ⟨⟨⟨(89/210), (17/40)⟩, ⟨(-10763/10000), (10427/25000)⟩, (237/4000), (95559/100000), (16479/50000), (21573/50000), (5639/100000), (237/4000), (51710047649/50000000000), ⟨(1235402291/2500000000), (99664437/200000000)⟩, ⟨(-1072688335431/2000000000000), (1039201084599/5000000000000)⟩⟩,
   [⟨⟨(89/210), (17/40)⟩, [strip356Cell0, strip356Cell1, strip356Cell2]⟩]⟩

theorem strip356Box0_checked : strip356Box0.check 15 = true := by decide +kernel

def strip356Box1 : CountCover :=
  ⟨⟨⟨(89/210), (17/40)⟩, ⟨(41707/100000), (77487/100000)⟩, (1669/50000), (19489/20000), (30641/100000), (503/1250), (637/20000), (1669/50000), (51710047649/50000000000), ⟨(1235402291/2500000000), (1241471741/2500000000)⟩, ⟨(51524923350737/250000000000000), (96197920794867/250000000000000)⟩⟩,
   [⟨⟨(89/210), (17/40)⟩, [strip356Cell3]⟩]⟩

theorem strip356Box1_checked : strip356Box1.check 15 = true := by decide +kernel

def strip356Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip356Box0, strip356Box0_checked⟩,
   ⟨strip356Box1, strip356Box1_checked⟩]

end Sharp.Step15.CountPlacement
