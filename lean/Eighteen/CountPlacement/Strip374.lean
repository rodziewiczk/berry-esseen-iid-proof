module

public import Eighteen.Cover.Strip374

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip374Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(187/420), (25/56)⟩, ⟨(-1/2), 0⟩, strip374From0.certified 0 (by decide +kernel)⟩

def strip374Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(187/420), (25/56)⟩, ⟨0, (1/2)⟩, strip374From0.certified 1 (by decide +kernel)⟩

def strip374Box0 : CountCover :=
  ⟨⟨⟨(187/420), (25/56)⟩, ⟨(-42929/50000), (34847/50000)⟩, (1709/50000), (6113/6250), (7563/25000), (4469/12500), (3161/100000), (1709/50000), (284854009/280000000), ⟨(2484960431/5000000000), (4990280463/10000000000)⟩, ⟨(-214227749996127/500000000000000), (173896303294161/500000000000000)⟩⟩,
   [⟨⟨(187/420), (25/56)⟩, [strip374Cell0, strip374Cell1]⟩]⟩

theorem strip374Box0_checked : strip374Box0.check 18 = true := by decide +kernel

def strip374Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip374Box0, strip374Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
