module

public import Eighteen.Cover.Strip307

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip307Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(307/840), (11/30)⟩, ⟨(-1/2), 0⟩, strip307From0.certified 0 (by decide +kernel)⟩

def strip307Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(307/840), (11/30)⟩, ⟨0, (1/2)⟩, strip307From0.certified 1 (by decide +kernel)⟩

def strip307Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(307/840), (11/30)⟩, ⟨(-1/2), 0⟩, strip307From0.certified 2 (by decide +kernel)⟩

def strip307Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(307/840), (11/30)⟩, ⟨0, (1/2)⟩, strip307From0.certified 3 (by decide +kernel)⟩

def strip307Box0 : CountCover :=
  ⟨⟨⟨(307/840), (11/30)⟩, ⟨(-69537/50000), (26047/25000)⟩, (5059/50000), (46989/50000), (17287/50000), (2623/5000), (5059/50000), (4471/50000), (333406371569/300000000000), ⟨(2407817189/5000000000), (2438459213/5000000000)⟩, ⟨(-169563138294381/250000000000000), (63514547121011/125000000000000)⟩⟩,
   [⟨⟨(307/840), (11/30)⟩, [strip307Cell0, strip307Cell1, strip307Cell2, strip307Cell3]⟩]⟩

theorem strip307Box0_checked : strip307Box0.check 18 = true := by decide +kernel

def strip307Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip307Box0, strip307Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
