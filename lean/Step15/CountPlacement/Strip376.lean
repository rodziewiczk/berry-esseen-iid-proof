module

public import Step15.Cover.Strip376

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip376Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(47/105), (377/840)⟩, ⟨0, (1/2)⟩, strip376From0.certified 0 (by decide +kernel)⟩

def strip376Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(47/105), (377/840)⟩, ⟨(-1/2), 0⟩, strip376From0.certified 1 (by decide +kernel)⟩

def strip376Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(47/105), (377/840)⟩, ⟨(-1/2), 0⟩, strip376From0.certified 2 (by decide +kernel)⟩

def strip376Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(47/105), (377/840)⟩, ⟨0, (1/2)⟩, strip376From0.certified 3 (by decide +kernel)⟩

def strip376Box0 : CountCover :=
  ⟨⟨⟨(47/105), (377/840)⟩, ⟨(-887/1000), (21347/50000)⟩, (929/25000), (48599/50000), (1573/5000), (9271/25000), (849/25000), (929/25000), (8532885678409/8400000000000), ⟨(4972486659/10000000000), (31241053/62500000)⟩, ⟨(-27710814011/62500000000), (666902758391/3125000000000)⟩⟩,
   [⟨⟨(47/105), (377/840)⟩, [strip376Cell0, strip376Cell1]⟩]⟩

theorem strip376Box0_checked : strip376Box0.check 15 = true := by decide +kernel

def strip376Box1 : CountCover :=
  ⟨⟨⟨(47/105), (377/840)⟩, ⟨(42693/100000), (33773/50000)⟩, (869/50000), (49329/50000), (7479/25000), (34791/100000), (1607/100000), (869/50000), (8532885678409/8400000000000), ⟨(4972486659/10000000000), (4985360587/10000000000)⟩, ⟨(212290372932687/1000000000000000), (168370583104751/500000000000000)⟩⟩,
   [⟨⟨(47/105), (377/840)⟩, [strip376Cell2, strip376Cell3]⟩]⟩

theorem strip376Box1_checked : strip376Box1.check 15 = true := by decide +kernel

def strip376Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip376Box0, strip376Box0_checked⟩,
   ⟨strip376Box1, strip376Box1_checked⟩]

end Sharp.Step15.CountPlacement
