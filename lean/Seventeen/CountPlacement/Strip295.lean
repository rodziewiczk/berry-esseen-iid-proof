module

public import Seventeen.Cover.Strip295

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip295Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(59/168), (37/105)⟩, ⟨0, (1/4)⟩, strip295From0.certified 0 (by decide +kernel)⟩

def strip295Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(59/168), (37/105)⟩, ⟨(1/4), (1/2)⟩, strip295From0.certified 1 (by decide +kernel)⟩

def strip295Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(59/168), (37/105)⟩, ⟨(-1/2), 0⟩, strip295From0.certified 2 (by decide +kernel)⟩

def strip295Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(59/168), (37/105)⟩, ⟨0, (1/4)⟩, strip295From0.certified 3 (by decide +kernel)⟩

def strip295Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(59/168), (37/105)⟩, ⟨(1/4), (1/2)⟩, strip295From0.certified 4 (by decide +kernel)⟩

def strip295Cell5 : CountRectangle :=
  ⟨5, 7, ⟨(59/168), (37/105)⟩, ⟨(-1/2), 0⟩, strip295From0.certified 5 (by decide +kernel)⟩

def strip295Box0 : CountCover :=
  ⟨⟨⟨(59/168), (37/105)⟩, ⟨(-39693/25000), (59559/50000)⟩, (13529/100000), (45923/50000), (38781/100000), (58711/100000), (13529/100000), (11269/100000), (398260930947/350000000000), ⟨(298338973/625000000), (971940023/2000000000)⟩, ⟨(-38579215332939/50000000000000), (57887775829857/100000000000000)⟩⟩,
   [⟨⟨(59/168), (37/105)⟩, [strip295Cell0, strip295Cell1, strip295Cell2, strip295Cell3, strip295Cell4, strip295Cell5]⟩]⟩

theorem strip295Box0_checked : strip295Box0.check 17 = true := by decide +kernel

def strip295Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip295Box0, strip295Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
