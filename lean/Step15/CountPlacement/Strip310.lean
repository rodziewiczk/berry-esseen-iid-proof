module

public import Step15.Cover.Strip310

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip310Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(31/84), (311/840)⟩, ⟨(-1/2), 0⟩, strip310From0.certified 0 (by decide +kernel)⟩

def strip310Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(31/84), (311/840)⟩, ⟨0, (1/2)⟩, strip310From0.certified 1 (by decide +kernel)⟩

def strip310Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(31/84), (311/840)⟩, ⟨0, (1/4)⟩, strip310From0.certified 2 (by decide +kernel)⟩

def strip310Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(31/84), (311/840)⟩, ⟨(1/4), (1/2)⟩, strip310From0.certified 3 (by decide +kernel)⟩

def strip310Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(31/84), (311/840)⟩, ⟨(-1/2), 0⟩, strip310From0.certified 4 (by decide +kernel)⟩

def strip310Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(31/84), (311/840)⟩, ⟨(-1/2), 0⟩, strip310From0.certified 5 (by decide +kernel)⟩

def strip310Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(31/84), (311/840)⟩, ⟨0, (1/2)⟩, strip310From0.certified 6 (by decide +kernel)⟩

def strip310Box0 : CountCover :=
  ⟨⟨⟨(31/84), (311/840)⟩, ⟨(-142551/100000), (-76753/100000)⟩, (2297/25000), (93467/100000), (1803/5000), (53613/100000), (2297/25000), (256/3125), (773654783879/700000000000), ⟨(2412734309/5000000000), (2445849451/5000000000)⟩, ⟨(-348658285089501/500000000000000), (-185184596418677/500000000000000)⟩⟩,
   [⟨⟨(31/84), (311/840)⟩, [strip310Cell0, strip310Cell1]⟩]⟩

theorem strip310Box0_checked : strip310Box0.check 15 = true := by decide +kernel

def strip310Box1 : CountCover :=
  ⟨⟨⟨(31/84), (311/840)⟩, ⟨(-38377/50000), (40427/100000)⟩, (2627/20000), (45353/50000), (39129/100000), (28879/50000), (2627/20000), (11659/100000), (773654783879/700000000000), ⟨(2412734309/5000000000), (491852127/1000000000)⟩, ⟨(-18875809077879/50000000000000), (19884105938229/100000000000000)⟩⟩,
   [⟨⟨(31/84), (311/840)⟩, [strip310Cell2, strip310Cell3, strip310Cell4]⟩]⟩

theorem strip310Box1_checked : strip310Box1.check 15 = true := by decide +kernel

def strip310Box2 : CountCover :=
  ⟨⟨⟨(31/84), (311/840)⟩, ⟨(20213/50000), (25317/25000)⟩, (3711/50000), (94659/100000), (16991/50000), (12933/25000), (3711/50000), (1667/25000), (773654783879/700000000000), ⟨(2412734309/5000000000), (4879650071/10000000000)⟩, ⟨(48768598587817/250000000000000), (123538100847507/250000000000000)⟩⟩,
   [⟨⟨(31/84), (311/840)⟩, [strip310Cell5, strip310Cell6]⟩]⟩

theorem strip310Box2_checked : strip310Box2.check 15 = true := by decide +kernel

def strip310Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip310Box0, strip310Box0_checked⟩,
   ⟨strip310Box1, strip310Box1_checked⟩,
   ⟨strip310Box2, strip310Box2_checked⟩]

end Sharp.Step15.CountPlacement
