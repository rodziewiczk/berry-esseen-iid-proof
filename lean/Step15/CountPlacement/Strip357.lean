module

public import Step15.Cover.Strip357

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip357Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(17/40), (179/420)⟩, ⟨(-1/2), 0⟩, strip357From0.certified 0 (by decide +kernel)⟩

def strip357Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(17/40), (179/420)⟩, ⟨0, (1/2)⟩, strip357From0.certified 1 (by decide +kernel)⟩

def strip357Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(17/40), (179/420)⟩, ⟨(-1/2), 0⟩, strip357From0.certified 2 (by decide +kernel)⟩

def strip357Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(17/40), (179/420)⟩, ⟨(-1/2), 0⟩, strip357From0.certified 3 (by decide +kernel)⟩

def strip357Box0 : CountCover :=
  ⟨⟨⟨(17/40), (179/420)⟩, ⟨(-53299/50000), (10427/25000)⟩, (29/500), (2989/3125), (16421/50000), (21409/50000), (5513/100000), (29/500), (36158844051/35000000000), ⟨(4943429983/10000000000), (623020391/1250000000)⟩, ⟨(-33206363819909/62500000000000), (6496233616957/31250000000000)⟩⟩,
   [⟨⟨(17/40), (179/420)⟩, [strip357Cell0, strip357Cell1, strip357Cell2]⟩]⟩

theorem strip357Box0_checked : strip357Box0.check 15 = true := by decide +kernel

def strip357Box1 : CountCover :=
  ⟨⟨⟨(17/40), (179/420)⟩, ⟨(41707/100000), (19247/25000)⟩, (1631/50000), (97503/100000), (15293/50000), (9993/25000), (3107/100000), (1631/50000), (36158844051/35000000000), ⟨(4943429983/10000000000), (993432073/2000000000)⟩, ⟨(206175634300981/1000000000000000), (19120587109031/50000000000000)⟩⟩,
   [⟨⟨(17/40), (179/420)⟩, [strip357Cell3]⟩]⟩

theorem strip357Box1_checked : strip357Box1.check 15 = true := by decide +kernel

def strip357Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip357Box0, strip357Box0_checked⟩,
   ⟨strip357Box1, strip357Box1_checked⟩]

end Sharp.Step15.CountPlacement
