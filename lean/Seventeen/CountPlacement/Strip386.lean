module

public import Seventeen.Cover.Strip386

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip386Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(193/420), (129/280)⟩, ⟨0, (1/2)⟩, strip386From0.certified 0 (by decide +kernel)⟩

def strip386Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(193/420), (129/280)⟩, ⟨(-1/2), 0⟩, strip386From0.certified 1 (by decide +kernel)⟩

def strip386Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(193/420), (129/280)⟩, ⟨0, (1/2)⟩, strip386From0.certified 2 (by decide +kernel)⟩

def strip386Box0 : CountCover :=
  ⟨⟨⟨(193/420), (129/280)⟩, ⟨(-38281/50000), (6429/10000)⟩, (2341/100000), (98391/100000), (7539/25000), (4087/12500), (67/3125), (2341/100000), (2826022400279/2800000000000), ⟨(99671797/200000000), (4998336639/10000000000)⟩, ⟨(-191341324877559/500000000000000), (32134306252131/100000000000000)⟩⟩,
   [⟨⟨(193/420), (129/280)⟩, [strip386Cell0, strip386Cell1, strip386Cell2]⟩]⟩

theorem strip386Box0_checked : strip386Box0.check 17 = true := by decide +kernel

def strip386Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip386Box0, strip386Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
