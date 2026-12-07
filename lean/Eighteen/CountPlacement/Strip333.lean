module

public import Eighteen.Cover.Strip333

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip333Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(111/280), (167/420)⟩, ⟨(-1/2), 0⟩, strip333From0.certified 0 (by decide +kernel)⟩

def strip333Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(111/280), (167/420)⟩, ⟨0, (1/2)⟩, strip333From0.certified 1 (by decide +kernel)⟩

def strip333Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(111/280), (167/420)⟩, ⟨(-1/2), 0⟩, strip333From0.certified 2 (by decide +kernel)⟩

def strip333Box0 : CountCover :=
  ⟨⟨⟨(111/280), (167/420)⟩, ⟨(-118799/100000), (18097/20000)⟩, (7207/100000), (95427/100000), (32289/100000), (23121/50000), (7207/100000), (1763/25000), (93142164529/87500000000), ⟨(611444191/1250000000), (616849391/1250000000)⟩, ⟨(-73281090801409/125000000000000), (11163123428927/25000000000000)⟩⟩,
   [⟨⟨(111/280), (167/420)⟩, [strip333Cell0, strip333Cell1, strip333Cell2]⟩]⟩

theorem strip333Box0_checked : strip333Box0.check 18 = true := by decide +kernel

def strip333Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip333Box0, strip333Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
