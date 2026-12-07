module

public import Seventeen.Cover.Strip333

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip333Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(111/280), (167/420)⟩, ⟨0, (1/2)⟩, strip333From0.certified 0 (by decide +kernel)⟩

def strip333Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(111/280), (167/420)⟩, ⟨(-1/2), 0⟩, strip333From0.certified 1 (by decide +kernel)⟩

def strip333Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(111/280), (167/420)⟩, ⟨0, (1/2)⟩, strip333From0.certified 2 (by decide +kernel)⟩

def strip333Box0 : CountCover :=
  ⟨⟨⟨(111/280), (167/420)⟩, ⟨(-12177/10000), (23213/25000)⟩, (1901/25000), (3797/4000), (16571/50000), (11797/25000), (1901/25000), (1857/25000), (93142164529/87500000000), ⟨(611444191/1250000000), (2469772671/5000000000)⟩, ⟨(-30074421814767/50000000000000), (57330833011923/125000000000000)⟩⟩,
   [⟨⟨(111/280), (167/420)⟩, [strip333Cell0, strip333Cell1, strip333Cell2]⟩]⟩

theorem strip333Box0_checked : strip333Box0.check 17 = true := by decide +kernel

def strip333Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip333Box0, strip333Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
