module

public import Seventeen.Cover.Strip307

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip307Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(307/840), (11/30)⟩, ⟨(-1/2), 0⟩, strip307From0.certified 0 (by decide +kernel)⟩

def strip307Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(307/840), (11/30)⟩, ⟨0, (1/2)⟩, strip307From0.certified 1 (by decide +kernel)⟩

def strip307Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(307/840), (11/30)⟩, ⟨(-1/2), 0⟩, strip307From0.certified 2 (by decide +kernel)⟩

def strip307Box0 : CountCover :=
  ⟨⟨⟨(307/840), (11/30)⟩, ⟨(-9051/6250), (54363/50000)⟩, (1389/12500), (93059/100000), (36181/100000), (27081/50000), (1389/12500), (4891/50000), (333406371569/300000000000), ⟨(2407817189/5000000000), (610786753/1250000000)⟩, ⟨(-5528230901403/7812500000000), (33204200253339/62500000000000)⟩⟩,
   [⟨⟨(307/840), (11/30)⟩, [strip307Cell0, strip307Cell1, strip307Cell2]⟩]⟩

theorem strip307Box0_checked : strip307Box0.check 17 = true := by decide +kernel

def strip307Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip307Box0, strip307Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
