module

public import Seventeen.Cover.Strip313

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip313Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(313/840), (157/420)⟩, ⟨(-1/2), 0⟩, strip313From0.certified 0 (by decide +kernel)⟩

def strip313Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(313/840), (157/420)⟩, ⟨0, (1/2)⟩, strip313From0.certified 1 (by decide +kernel)⟩

def strip313Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(313/840), (157/420)⟩, ⟨(-1/2), 0⟩, strip313From0.certified 2 (by decide +kernel)⟩

def strip313Box0 : CountCover :=
  ⟨⟨⟨(313/840), (157/420)⟩, ⟨(-69549/50000), (26159/25000)⟩, (10187/100000), (93533/100000), (17649/50000), (6531/12500), (10187/100000), (9193/100000), (923397013619/840000000000), ⟨(2417509529/5000000000), (489967669/1000000000)⟩, ⟨(-34076761411281/50000000000000), (12817064253371/25000000000000)⟩⟩,
   [⟨⟨(313/840), (157/420)⟩, [strip313Cell0, strip313Cell1, strip313Cell2]⟩]⟩

theorem strip313Box0_checked : strip313Box0.check 17 = true := by decide +kernel

def strip313Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip313Box0, strip313Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
