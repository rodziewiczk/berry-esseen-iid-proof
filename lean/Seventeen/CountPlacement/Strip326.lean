module

public import Seventeen.Cover.Strip326

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip326Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(163/420), (109/280)⟩, ⟨(-1/2), 0⟩, strip326From0.certified 0 (by decide +kernel)⟩

def strip326Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(163/420), (109/280)⟩, ⟨0, (1/2)⟩, strip326From0.certified 1 (by decide +kernel)⟩

def strip326Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(163/420), (109/280)⟩, ⟨(-1/2), 0⟩, strip326From0.certified 2 (by decide +kernel)⟩

def strip326Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(163/420), (109/280)⟩, ⟨0, (1/2)⟩, strip326From0.certified 3 (by decide +kernel)⟩

def strip326Box0 : CountCover :=
  ⟨⟨⟨(163/420), (109/280)⟩, ⟨(-12771/10000), (12101/12500)⟩, (4227/50000), (47227/50000), (33811/100000), (1957/4000), (4227/50000), (4021/50000), (430293597941/400000000000), ⟨(2436582259/5000000000), (76978349/156250000)⟩, ⟨(-983090495079/1562500000000), (931515001249/1953125000000)⟩⟩,
   [⟨⟨(163/420), (109/280)⟩, [strip326Cell0, strip326Cell1, strip326Cell2, strip326Cell3]⟩]⟩

theorem strip326Box0_checked : strip326Box0.check 17 = true := by decide +kernel

def strip326Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip326Box0, strip326Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
