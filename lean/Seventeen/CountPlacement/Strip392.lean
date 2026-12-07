module

public import Seventeen.Cover.Strip392

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip392Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(7/15), (131/280)⟩, ⟨(-1/2), 0⟩, strip392From0.certified 0 (by decide +kernel)⟩

def strip392Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(7/15), (131/280)⟩, ⟨0, (1/2)⟩, strip392From0.certified 1 (by decide +kernel)⟩

def strip392Box0 : CountCover :=
  ⟨⟨⟨(7/15), (131/280)⟩, ⟨(-71153/100000), (12199/20000)⟩, (1739/100000), (24697/25000), (7497/25000), (6171/20000), (399/25000), (1739/100000), (1408699561123/1400000000000), ⟨(997775303/2000000000), (4999897779/10000000000)⟩, ⟨(-355757726669187/1000000000000000), (60993753006021/200000000000000)⟩⟩,
   [⟨⟨(7/15), (131/280)⟩, [strip392Cell0, strip392Cell1]⟩]⟩

theorem strip392Box0_checked : strip392Box0.check 17 = true := by decide +kernel

def strip392Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip392Box0, strip392Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
