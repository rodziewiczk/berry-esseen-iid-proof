module

public import Step16.Cover.Strip400

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip400Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(10/21), (401/840)⟩, ⟨0, (1/2)⟩, strip400From0.certified 0 (by decide +kernel)⟩

def strip400Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(10/21), (401/840)⟩, ⟨(-1/2), 0⟩, strip400From0.certified 1 (by decide +kernel)⟩

def strip400Box0 : CountCover :=
  ⟨⟨⟨(10/21), (401/840)⟩, ⟨(-64727/100000), (28699/50000)⟩, (1069/100000), (49597/50000), (15029/50000), (28717/100000), (493/50000), (1069/100000), (601844039/600000000), ⟨(624290981/1250000000), (625195599/1250000000)⟩, ⟨(-40467035536473/125000000000000), (17942488495701/62500000000000)⟩⟩,
   [⟨⟨(10/21), (401/840)⟩, [strip400Cell0, strip400Cell1]⟩]⟩

theorem strip400Box0_checked : strip400Box0.check 16 = true := by decide +kernel

def strip400Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip400Box0, strip400Box0_checked⟩]

end Sharp.Step16.CountPlacement
