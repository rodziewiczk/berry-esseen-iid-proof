module

public import Seventeen.Cover.Strip352

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip352Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(44/105), (353/840)⟩, ⟨(-1/2), 0⟩, strip352From0.certified 0 (by decide +kernel)⟩

def strip352Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(44/105), (353/840)⟩, ⟨0, (1/2)⟩, strip352From0.certified 1 (by decide +kernel)⟩

def strip352Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(44/105), (353/840)⟩, ⟨(-1/2), 0⟩, strip352From0.certified 2 (by decide +kernel)⟩

def strip352Box0 : CountCover :=
  ⟨⟨⟨(44/105), (353/840)⟩, ⟨(-105753/100000), (82481/100000)⟩, (569/10000), (48087/50000), (6351/20000), (8461/20000), (1097/20000), (569/10000), (1090687493407/1050000000000), ⟨(4934031941/10000000000), (2484879763/5000000000)⟩, ⟨(-262783489576539/500000000000000), (204955367732003/500000000000000)⟩⟩,
   [⟨⟨(44/105), (353/840)⟩, [strip352Cell0, strip352Cell1, strip352Cell2]⟩]⟩

theorem strip352Box0_checked : strip352Box0.check 17 = true := by decide +kernel

def strip352Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip352Box0, strip352Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
