module

public import Seventeen.Cover.Strip360

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip360Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(3/7), (361/840)⟩, ⟨(-1/2), 0⟩, strip360From0.certified 0 (by decide +kernel)⟩

def strip360Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(3/7), (361/840)⟩, ⟨0, (1/2)⟩, strip360From0.certified 1 (by decide +kernel)⟩

def strip360Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(3/7), (361/840)⟩, ⟨(-1/2), 0⟩, strip360From0.certified 2 (by decide +kernel)⟩

def strip360Box0 : CountCover :=
  ⟨⟨⟨(3/7), (361/840)⟩, ⟨(-9909/10000), (78223/100000)⟩, (4931/100000), (96691/100000), (6259/20000), (20093/50000), (2331/50000), (4931/100000), (2883850060979/2800000000000), ⟨(4948716593/10000000000), (4979630491/10000000000)⟩, ⟨(-49343158535319/100000000000000), (389521635897493/1000000000000000)⟩⟩,
   [⟨⟨(3/7), (361/840)⟩, [strip360Cell0, strip360Cell1, strip360Cell2]⟩]⟩

theorem strip360Box0_checked : strip360Box0.check 17 = true := by decide +kernel

def strip360Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip360Box0, strip360Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
