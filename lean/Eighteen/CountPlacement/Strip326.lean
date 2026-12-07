module

public import Eighteen.Cover.Strip326

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip326Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(163/420), (109/280)⟩, ⟨0, (1/2)⟩, strip326From0.certified 0 (by decide +kernel)⟩

def strip326Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(163/420), (109/280)⟩, ⟨(-1/2), 0⟩, strip326From0.certified 1 (by decide +kernel)⟩

def strip326Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(163/420), (109/280)⟩, ⟨0, (1/2)⟩, strip326From0.certified 2 (by decide +kernel)⟩

def strip326Box0 : CountCover :=
  ⟨⟨⟨(163/420), (109/280)⟩, ⟨(-15533/12500), (47041/50000)⟩, (7957/100000), (19007/20000), (8207/25000), (1497/3125), (7957/100000), (7591/100000), (430293597941/400000000000), ⟨(2436582259/5000000000), (984201001/2000000000)⟩, ⟨(-15287594148533/25000000000000), (46297799288041/100000000000000)⟩⟩,
   [⟨⟨(163/420), (109/280)⟩, [strip326Cell0, strip326Cell1, strip326Cell2]⟩]⟩

theorem strip326Box0_checked : strip326Box0.check 18 = true := by decide +kernel

def strip326Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip326Box0, strip326Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
