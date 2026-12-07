module

public import Eighteen.Cover.Strip313

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip313Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(313/840), (157/420)⟩, ⟨0, (1/2)⟩, strip313From0.certified 0 (by decide +kernel)⟩

def strip313Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(313/840), (157/420)⟩, ⟨(-1/2), 0⟩, strip313From0.certified 1 (by decide +kernel)⟩

def strip313Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(313/840), (157/420)⟩, ⟨0, (1/2)⟩, strip313From0.certified 2 (by decide +kernel)⟩

def strip313Box0 : CountCover :=
  ⟨⟨⟨(313/840), (157/420)⟩, ⟨(-67179/50000), (100903/100000)⟩, (9409/100000), (18863/20000), (16977/50000), (50869/100000), (9409/100000), (4263/50000), (923397013619/840000000000), ⟨(2417509529/5000000000), (611482811/1250000000)⟩, ⟨(-41078803760169/62500000000000), (61700450078333/125000000000000)⟩⟩,
   [⟨⟨(313/840), (157/420)⟩, [strip313Cell0, strip313Cell1, strip313Cell2]⟩]⟩

theorem strip313Box0_checked : strip313Box0.check 18 = true := by decide +kernel

def strip313Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip313Box0, strip313Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
