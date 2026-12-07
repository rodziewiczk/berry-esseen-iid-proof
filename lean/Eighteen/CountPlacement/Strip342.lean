module

public import Eighteen.Cover.Strip342

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip342Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(57/140), (49/120)⟩, ⟨(-1/2), 0⟩, strip342From0.certified 0 (by decide +kernel)⟩

def strip342Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(57/140), (49/120)⟩, ⟨0, (1/2)⟩, strip342From0.certified 1 (by decide +kernel)⟩

def strip342Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(57/140), (49/120)⟩, ⟨(-1/2), 0⟩, strip342From0.certified 2 (by decide +kernel)⟩

def strip342Box0 : CountCover :=
  ⟨⟨⟨(57/140), (49/120)⟩, ⟨(-13963/12500), (17181/20000)⟩, (79/1250), (2998/3125), (15857/50000), (44079/100000), (6273/100000), (79/1250), (1261718442821/1200000000000), ⟨(4913018939/10000000000), (61885521/125000000)⟩, ⟨(-864107529723/1562500000000), (1063255136301/2500000000000)⟩⟩,
   [⟨⟨(57/140), (49/120)⟩, [strip342Cell0, strip342Cell1, strip342Cell2]⟩]⟩

theorem strip342Box0_checked : strip342Box0.check 18 = true := by decide +kernel

def strip342Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip342Box0, strip342Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
