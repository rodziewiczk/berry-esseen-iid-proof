module

public import Step16.Cover.Strip346

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip346Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(173/420), (347/840)⟩, ⟨0, (1/2)⟩, strip346From0.certified 0 (by decide +kernel)⟩

def strip346Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(173/420), (347/840)⟩, ⟨(-1/2), 0⟩, strip346From0.certified 1 (by decide +kernel)⟩

def strip346Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(173/420), (347/840)⟩, ⟨0, (1/2)⟩, strip346From0.certified 2 (by decide +kernel)⟩

def strip346Box0 : CountCover :=
  ⟨⟨⟨(173/420), (347/840)⟩, ⟨(-28411/25000), (22009/25000)⟩, (3297/50000), (95303/100000), (6587/20000), (44823/100000), (202/3125), (3297/50000), (2929171370291/2800000000000), ⟨(246089023/500000000), (4965569579/10000000000)⟩, ⟨(-141076797308969/250000000000000), (109287220864211/250000000000000)⟩⟩,
   [⟨⟨(173/420), (347/840)⟩, [strip346Cell0, strip346Cell1, strip346Cell2]⟩]⟩

theorem strip346Box0_checked : strip346Box0.check 16 = true := by decide +kernel

def strip346Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip346Box0, strip346Box0_checked⟩]

end Sharp.Step16.CountPlacement
