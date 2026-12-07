module

public import Eighteen.Cover.Strip295

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip295Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(59/168), (37/105)⟩, ⟨(-1/2), 0⟩, strip295From0.certified 0 (by decide +kernel)⟩

def strip295Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(59/168), (37/105)⟩, ⟨0, (1/4)⟩, strip295From0.certified 1 (by decide +kernel)⟩

def strip295Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(59/168), (37/105)⟩, ⟨(1/4), (1/2)⟩, strip295From0.certified 2 (by decide +kernel)⟩

def strip295Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(59/168), (37/105)⟩, ⟨(-1/2), 0⟩, strip295From0.certified 3 (by decide +kernel)⟩

def strip295Box0 : CountCover :=
  ⟨⟨⟨(59/168), (37/105)⟩, ⟨(-1861/1250), (22249/20000)⟩, (11669/100000), (11659/12500), (3611/10000), (55877/100000), (11669/100000), (2447/25000), (398260930947/350000000000), ⟨(298338973/625000000), (484449579/1000000000)⟩, ⟨(-901560666519/1250000000000), (10778518683171/20000000000000)⟩⟩,
   [⟨⟨(59/168), (37/105)⟩, [strip295Cell0, strip295Cell1, strip295Cell2, strip295Cell3]⟩]⟩

theorem strip295Box0_checked : strip295Box0.check 18 = true := by decide +kernel

def strip295Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip295Box0, strip295Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
