module

public import Eighteen.Cover.Strip400

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip400Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(10/21), (401/840)⟩, ⟨0, (1/2)⟩, strip400From0.certified 0 (by decide +kernel)⟩

def strip400Cell1 : CountRectangle :=
  ⟨1, 9, ⟨(10/21), (401/840)⟩, ⟨(-1/2), 0⟩, strip400From0.certified 1 (by decide +kernel)⟩

def strip400Box0 : CountCover :=
  ⟨⟨⟨(10/21), (401/840)⟩, ⟨(-31467/50000), (55791/100000)⟩, (847/100000), (3977/4000), (29577/100000), (13987/50000), (787/100000), (847/100000), (601844039/600000000), ⟨(624290981/1250000000), (2499794663/5000000000)⟩, ⟨(-78661038660621/250000000000000), (139466044043433/500000000000000)⟩⟩,
   [⟨⟨(10/21), (401/840)⟩, [strip400Cell0, strip400Cell1]⟩]⟩

theorem strip400Box0_checked : strip400Box0.check 18 = true := by decide +kernel

def strip400Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip400Box0, strip400Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
