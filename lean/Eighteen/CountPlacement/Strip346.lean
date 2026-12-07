module

public import Eighteen.Cover.Strip346

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip346Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(173/420), (347/840)⟩, ⟨(-1/2), 0⟩, strip346From0.certified 0 (by decide +kernel)⟩

def strip346Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(173/420), (347/840)⟩, ⟨0, (1/2)⟩, strip346From0.certified 1 (by decide +kernel)⟩

def strip346Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(173/420), (347/840)⟩, ⟨(-1/2), 0⟩, strip346From0.certified 2 (by decide +kernel)⟩

def strip346Box0 : CountCover :=
  ⟨⟨⟨(173/420), (347/840)⟩, ⟨(-108567/100000), (41957/50000)⟩, (749/12500), (96163/100000), (15751/50000), (43087/100000), (5873/100000), (749/12500), (2929171370291/2800000000000), ⟨(246089023/500000000), (2478792303/5000000000)⟩, ⟨(-269115043959801/500000000000000), (104002688656971/250000000000000)⟩⟩,
   [⟨⟨(173/420), (347/840)⟩, [strip346Cell0, strip346Cell1, strip346Cell2]⟩]⟩

theorem strip346Box0_checked : strip346Box0.check 18 = true := by decide +kernel

def strip346Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip346Box0, strip346Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
