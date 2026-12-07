module

public import Seventeen.Cover.Strip363

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip363Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(121/280), (13/30)⟩, ⟨(-1/2), 0⟩, strip363From0.certified 0 (by decide +kernel)⟩

def strip363Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(121/280), (13/30)⟩, ⟨0, (1/2)⟩, strip363From0.certified 1 (by decide +kernel)⟩

def strip363Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(121/280), (13/30)⟩, ⟨(-1/2), 0⟩, strip363From0.certified 2 (by decide +kernel)⟩

def strip363Box0 : CountCover :=
  ⟨⟨⟨(121/280), (13/30)⟩, ⟨(-4827/5000), (7661/10000)⟩, (1159/25000), (96887/100000), (31103/100000), (39373/100000), (1089/25000), (1159/25000), (154042069811/150000000000), ⟨(4953740083/10000000000), (1245699137/2500000000)⟩, ⟨(-6012989734299/12500000000000), (9543301088557/25000000000000)⟩⟩,
   [⟨⟨(121/280), (13/30)⟩, [strip363Cell0, strip363Cell1, strip363Cell2]⟩]⟩

theorem strip363Box0_checked : strip363Box0.check 17 = true := by decide +kernel

def strip363Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip363Box0, strip363Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
