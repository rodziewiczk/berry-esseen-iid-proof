module

public import Eighteen.Cover.Strip376

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip376Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(47/105), (377/840)⟩, ⟨(-1/2), 0⟩, strip376From0.certified 0 (by decide +kernel)⟩

def strip376Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(47/105), (377/840)⟩, ⟨0, (1/2)⟩, strip376From0.certified 1 (by decide +kernel)⟩

def strip376Box0 : CountCover :=
  ⟨⟨⟨(47/105), (377/840)⟩, ⟨(-84153/100000), (34329/50000)⟩, (3221/100000), (97929/100000), (7541/25000), (17587/50000), (743/25000), (3221/100000), (8532885678409/8400000000000), ⟨(4972486659/10000000000), (4991682879/10000000000)⟩, ⟨(-420065089316487/1000000000000000), (171359481553191/500000000000000)⟩⟩,
   [⟨⟨(47/105), (377/840)⟩, [strip376Cell0, strip376Cell1]⟩]⟩

theorem strip376Box0_checked : strip376Box0.check 18 = true := by decide +kernel

def strip376Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip376Box0, strip376Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
