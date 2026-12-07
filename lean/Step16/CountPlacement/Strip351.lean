module

public import Step16.Cover.Strip351

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip351Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(117/280), (44/105)⟩, ⟨0, (1/2)⟩, strip351From0.certified 0 (by decide +kernel)⟩

def strip351Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(117/280), (44/105)⟩, ⟨(-1/2), 0⟩, strip351From0.certified 1 (by decide +kernel)⟩

def strip351Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(117/280), (44/105)⟩, ⟨0, (1/2)⟩, strip351From0.certified 2 (by decide +kernel)⟩

def strip351Box0 : CountCover :=
  ⟨⟨⟨(117/280), (44/105)⟩, ⟨(-109087/100000), (85093/100000)⟩, (6079/100000), (95683/100000), (6503/20000), (5433/12500), (2937/50000), (6079/100000), (109193031401/105000000000), ⟨(4932063979/10000000000), (497238461/1000000000)⟩, ⟨(-54242251995107/100000000000000), (42311512361873/100000000000000)⟩⟩,
   [⟨⟨(117/280), (44/105)⟩, [strip351Cell0, strip351Cell1, strip351Cell2]⟩]⟩

theorem strip351Box0_checked : strip351Box0.check 16 = true := by decide +kernel

def strip351Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip351Box0, strip351Box0_checked⟩]

end Sharp.Step16.CountPlacement
