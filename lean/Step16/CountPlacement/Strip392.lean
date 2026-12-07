module

public import Step16.Cover.Strip392

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip392Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(7/15), (131/280)⟩, ⟨0, (1/2)⟩, strip392From0.certified 0 (by decide +kernel)⟩

def strip392Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(7/15), (131/280)⟩, ⟨(-1/2), 0⟩, strip392From0.certified 1 (by decide +kernel)⟩

def strip392Box0 : CountCover :=
  ⟨⟨⟨(7/15), (131/280)⟩, ⟨(-72273/100000), (1937/3125)⟩, (233/12500), (9863/10000), (30299/100000), (3919/12500), (1703/100000), (233/12500), (1408699561123/1400000000000), ⟨(997775303/2000000000), (2500659097/5000000000)⟩, ⟨(-180730134917481/500000000000000), (4843776670889/15625000000000)⟩⟩,
   [⟨⟨(7/15), (131/280)⟩, [strip392Cell0, strip392Cell1]⟩]⟩

theorem strip392Box0_checked : strip392Box0.check 16 = true := by decide +kernel

def strip392Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip392Box0, strip392Box0_checked⟩]

end Sharp.Step16.CountPlacement
