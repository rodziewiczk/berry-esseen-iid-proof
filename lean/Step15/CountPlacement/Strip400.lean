module

public import Step15.Cover.Strip400

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip400Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(10/21), (401/840)⟩, ⟨(-1/2), 0⟩, strip400From0.certified 0 (by decide +kernel)⟩

def strip400Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(10/21), (401/840)⟩, ⟨0, (1/2)⟩, strip400From0.certified 1 (by decide +kernel)⟩

def strip400Box0 : CountCover :=
  ⟨⟨⟨(10/21), (401/840)⟩, ⟨(-32987/50000), (29261/50000)⟩, (151/12500), (49519/50000), (30363/100000), (5853/20000), (1107/100000), (151/12500), (601844039/600000000), ⟨(624290981/1250000000), (5002936259/10000000000)⟩, ⟨(-165031858375633/500000000000000), (146390917874599/500000000000000)⟩⟩,
   [⟨⟨(10/21), (401/840)⟩, [strip400Cell0, strip400Cell1]⟩]⟩

theorem strip400Box0_checked : strip400Box0.check 15 = true := by decide +kernel

def strip400Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip400Box0, strip400Box0_checked⟩]

end Sharp.Step15.CountPlacement
