module

public import Eighteen.Cover.Strip351

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip351Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(117/280), (44/105)⟩, ⟨0, (1/2)⟩, strip351From0.certified 0 (by decide +kernel)⟩

def strip351Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(117/280), (44/105)⟩, ⟨(-1/2), 0⟩, strip351From0.certified 1 (by decide +kernel)⟩

def strip351Box0 : CountCover :=
  ⟨⟨⟨(117/280), (44/105)⟩, ⟨(-13081/12500), (81391/100000)⟩, (5559/100000), (96451/100000), (31231/100000), (2617/6250), (5373/100000), (5559/100000), (109193031401/105000000000), ⟨(4932063979/10000000000), (1241307389/2500000000)⟩, ⟨(-16237541955509/31250000000000), (101031249698099/250000000000000)⟩⟩,
   [⟨⟨(117/280), (44/105)⟩, [strip351Cell0, strip351Cell1]⟩]⟩

theorem strip351Box0_checked : strip351Box0.check 18 = true := by decide +kernel

def strip351Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip351Box0, strip351Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
