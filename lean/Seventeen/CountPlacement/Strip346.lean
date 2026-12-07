module

public import Seventeen.Cover.Strip346

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip346Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(173/420), (347/840)⟩, ⟨0, (1/2)⟩, strip346From0.certified 0 (by decide +kernel)⟩

def strip346Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(173/420), (347/840)⟩, ⟨(-1/2), 0⟩, strip346From0.certified 1 (by decide +kernel)⟩

def strip346Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(173/420), (347/840)⟩, ⟨0, (1/2)⟩, strip346From0.certified 2 (by decide +kernel)⟩

def strip346Box0 : CountCover :=
  ⟨⟨⟨(173/420), (347/840)⟩, ⟨(-27699/25000), (21431/25000)⟩, (1251/20000), (47891/50000), (16073/50000), (43883/100000), (6131/100000), (1251/20000), (2929171370291/2800000000000), ⟨(246089023/500000000), (992223713/2000000000)⟩, ⟨(-27483604626387/50000000000000), (21264346393303/50000000000000)⟩⟩,
   [⟨⟨(173/420), (347/840)⟩, [strip346Cell0, strip346Cell1, strip346Cell2]⟩]⟩

theorem strip346Box0_checked : strip346Box0.check 17 = true := by decide +kernel

def strip346Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip346Box0, strip346Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
