module

public import Eighteen.Cover.Strip357

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip357Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(17/40), (179/420)⟩, ⟨0, (1/2)⟩, strip357From0.certified 0 (by decide +kernel)⟩

def strip357Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(17/40), (179/420)⟩, ⟨(-1/2), 0⟩, strip357From0.certified 1 (by decide +kernel)⟩

def strip357Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(17/40), (179/420)⟩, ⟨0, (1/2)⟩, strip357From0.certified 2 (by decide +kernel)⟩

def strip357Box0 : CountCover :=
  ⟨⟨⟨(17/40), (179/420)⟩, ⟨(-12483/12500), (1567/2000)⟩, (251/5000), (48399/50000), (15461/50000), (10081/25000), (4783/100000), (251/5000), (36158844051/35000000000), ⟨(4943429983/10000000000), (621667419/1250000000)⟩, ⟨(-7760274391377/15625000000000), (974152845573/2500000000000)⟩⟩,
   [⟨⟨(17/40), (179/420)⟩, [strip357Cell0, strip357Cell1, strip357Cell2]⟩]⟩

theorem strip357Box0_checked : strip357Box0.check 18 = true := by decide +kernel

def strip357Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip357Box0, strip357Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
