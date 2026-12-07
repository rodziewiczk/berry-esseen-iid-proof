module

public import Seventeen.Cover.Strip376

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip376Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(47/105), (377/840)⟩, ⟨0, (1/2)⟩, strip376From0.certified 0 (by decide +kernel)⟩

def strip376Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(47/105), (377/840)⟩, ⟨(-1/2), 0⟩, strip376From0.certified 1 (by decide +kernel)⟩

def strip376Box0 : CountCover :=
  ⟨⟨⟨(47/105), (377/840)⟩, ⟨(-85357/100000), (69697/100000)⟩, (3353/100000), (97733/100000), (6107/20000), (17849/50000), (617/20000), (3353/100000), (8532885678409/8400000000000), ⟨(4972486659/10000000000), (199740587/400000000)⟩, ⟨(-17049257284559/40000000000000), (13921319692139/40000000000000)⟩⟩,
   [⟨⟨(47/105), (377/840)⟩, [strip376Cell0, strip376Cell1]⟩]⟩

theorem strip376Box0_checked : strip376Box0.check 17 = true := by decide +kernel

def strip376Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip376Box0, strip376Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
