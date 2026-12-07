module

public import Seventeen.Cover.Strip361

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip361Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(361/840), (181/420)⟩, ⟨(-1/2), 0⟩, strip361From0.certified 0 (by decide +kernel)⟩

def strip361Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(361/840), (181/420)⟩, ⟨0, (1/2)⟩, strip361From0.certified 1 (by decide +kernel)⟩

def strip361Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(361/840), (181/420)⟩, ⟨(-1/2), 0⟩, strip361From0.certified 2 (by decide +kernel)⟩

def strip361Box0 : CountCover :=
  ⟨⟨⟨(361/840), (181/420)⟩, ⟨(-98251/100000), (38847/50000)⟩, (967/20000), (24189/25000), (3903/12500), (9981/25000), (57/1250), (967/20000), (617357103431/600000000000), ⟨(1237605071/2500000000), (49807283/100000000)⟩, ⟨(-4893615362033/10000000000000), (1934863522701/5000000000000)⟩⟩,
   [⟨⟨(361/840), (181/420)⟩, [strip361Cell0, strip361Cell1, strip361Cell2]⟩]⟩

theorem strip361Box0_checked : strip361Box0.check 17 = true := by decide +kernel

def strip361Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip361Box0, strip361Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
