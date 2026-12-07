module

public import Step15.Cover.Strip386

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip386Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(193/420), (172431267650129/375000000000000)⟩, ⟨0, (1/2)⟩, strip386From0.certified 0 (by decide +kernel)⟩

def strip386Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(193/420), (129/280)⟩, ⟨(-1/2), 0⟩, strip386From0.certified 1 (by decide +kernel)⟩

def strip386Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(193/420), (129/280)⟩, ⟨0, (1/2)⟩, strip386From0.certified 2 (by decide +kernel)⟩

def strip386Box0 : CountCover :=
  ⟨⟨⟨(193/420), (129/280)⟩, ⟨(-15883/20000), (6679/10000)⟩, (2647/100000), (48987/50000), (30949/100000), (33901/100000), (1201/50000), (2647/100000), (2826022400279/2800000000000), ⟨(99671797/200000000), (625276563/1250000000)⟩, ⟨(-9931267650129/25000000000000), (4176222164277/12500000000000)⟩⟩,
   [⟨⟨(193/420), (172431267650129/375000000000000)⟩, [strip386Cell0, strip386Cell1, strip386Cell2]⟩,
    ⟨⟨(172431267650129/375000000000000), (129/280)⟩, [strip386Cell1, strip386Cell2]⟩]⟩

theorem strip386Box0_checked : strip386Box0.check 15 = true := by decide +kernel

def strip386Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip386Box0, strip386Box0_checked⟩]

end Sharp.Step15.CountPlacement
