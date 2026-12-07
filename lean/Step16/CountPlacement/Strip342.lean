module

public import Step16.Cover.Strip342

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip342Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(57/140), (49/120)⟩, ⟨(-1/2), 0⟩, strip342From0.certified 0 (by decide +kernel)⟩

def strip342Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(57/140), (49/120)⟩, ⟨0, (1/2)⟩, strip342From0.certified 1 (by decide +kernel)⟩

def strip342Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(57/140), (49/120)⟩, ⟨(-1/2), 0⟩, strip342From0.certified 2 (by decide +kernel)⟩

def strip342Box0 : CountCover :=
  ⟨⟨⟨(57/140), (49/120)⟩, ⟨(-117297/100000), (90413/100000)⟩, (6999/100000), (23749/25000), (2081/6250), (9183/20000), (6951/100000), (6999/100000), (1261718442821/1200000000000), ⟨(4913018939/10000000000), (1239888093/2500000000)⟩, ⟨(-145435153644621/250000000000000), (112102002152409/250000000000000)⟩⟩,
   [⟨⟨(57/140), (49/120)⟩, [strip342Cell0, strip342Cell1, strip342Cell2]⟩]⟩

theorem strip342Box0_checked : strip342Box0.check 16 = true := by decide +kernel

def strip342Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip342Box0, strip342Box0_checked⟩]

end Sharp.Step16.CountPlacement
