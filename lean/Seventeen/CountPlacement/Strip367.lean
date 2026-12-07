module

public import Seventeen.Cover.Strip367

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip367Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(367/840), (46/105)⟩, ⟨(-1/2), 0⟩, strip367From0.certified 0 (by decide +kernel)⟩

def strip367Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(367/840), (46/105)⟩, ⟨0, (1/2)⟩, strip367From0.certified 1 (by decide +kernel)⟩

def strip367Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(367/840), (46/105)⟩, ⟨(-1/2), 0⟩, strip367From0.certified 2 (by decide +kernel)⟩

def strip367Box0 : CountCover :=
  ⟨⟨⟨(367/840), (46/105)⟩, ⟨(-4657/5000), (74487/100000)⟩, (1061/25000), (48573/50000), (7727/25000), (4783/12500), (99/2500), (1061/25000), (358120457393/350000000000), ⟨(99200603/200000000), (4986624821/10000000000)⟩, ⟨(-23222711791397/50000000000000), (371438723041827/1000000000000000)⟩⟩,
   [⟨⟨(367/840), (46/105)⟩, [strip367Cell0, strip367Cell1, strip367Cell2]⟩]⟩

theorem strip367Box0_checked : strip367Box0.check 17 = true := by decide +kernel

def strip367Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip367Box0, strip367Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
