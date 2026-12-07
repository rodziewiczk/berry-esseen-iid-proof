module

public import Step16.Cover.Strip376

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip376Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(47/105), (377/840)⟩, ⟨(-1/2), 0⟩, strip376From0.certified 0 (by decide +kernel)⟩

def strip376Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(47/105), (377/840)⟩, ⟨0, (1/2)⟩, strip376From0.certified 1 (by decide +kernel)⟩

def strip376Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(47/105), (377/840)⟩, ⟨(-1/2), 0⟩, strip376From0.certified 2 (by decide +kernel)⟩

def strip376Box0 : CountCover :=
  ⟨⟨⟨(47/105), (377/840)⟩, ⟨(-5427/6250), (70979/100000)⟩, (3513/100000), (19499/20000), (619/2000), (4541/12500), (1611/50000), (3513/100000), (8532885678409/8400000000000), ⟨(4972486659/10000000000), (1248937449/2500000000)⟩, ⟨(-6777983535723/15625000000000), (88648331192571/250000000000000)⟩⟩,
   [⟨⟨(47/105), (377/840)⟩, [strip376Cell0, strip376Cell1, strip376Cell2]⟩]⟩

theorem strip376Box0_checked : strip376Box0.check 16 = true := by decide +kernel

def strip376Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip376Box0, strip376Box0_checked⟩]

end Sharp.Step16.CountPlacement
