module

public import Step15.Cover.Strip351

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip351Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(117/280), (44/105)⟩, ⟨(-1/2), 0⟩, strip351From0.certified 0 (by decide +kernel)⟩

def strip351Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(117/280), (44/105)⟩, ⟨0, (1/2)⟩, strip351From0.certified 1 (by decide +kernel)⟩

def strip351Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(117/280), (44/105)⟩, ⟨0, (1/2)⟩, strip351From0.certified 2 (by decide +kernel)⟩

def strip351Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(117/280), (44/105)⟩, ⟨(-1/2), 0⟩, strip351From0.certified 3 (by decide +kernel)⟩

def strip351Box0 : CountCover :=
  ⟨⟨⟨(117/280), (44/105)⟩, ⟨(-28203/25000), (8317/20000)⟩, (3259/50000), (95109/100000), (6701/20000), (11171/25000), (6297/100000), (3259/50000), (109193031401/105000000000), ⟨(4932063979/10000000000), (4977871487/10000000000)⟩, ⟨(-140390909547861/250000000000000), (41400957157379/200000000000000)⟩⟩,
   [⟨⟨(117/280), (44/105)⟩, [strip351Cell0, strip351Cell1]⟩]⟩

theorem strip351Box0_checked : strip351Box0.check 15 = true := by decide +kernel

def strip351Box1 : CountCover :=
  ⟨⟨⟨(117/280), (44/105)⟩, ⟨(2599/6250), (79959/100000)⟩, (3719/100000), (3036/3125), (30853/100000), (20759/50000), (3591/100000), (3719/100000), (109193031401/105000000000), ⟨(4932063979/10000000000), (4959093117/10000000000)⟩, ⟨(12818434281421/62500000000000), (396524126542203/1000000000000000)⟩⟩,
   [⟨⟨(117/280), (44/105)⟩, [strip351Cell2, strip351Cell3]⟩]⟩

theorem strip351Box1_checked : strip351Box1.check 15 = true := by decide +kernel

def strip351Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip351Box0, strip351Box0_checked⟩,
   ⟨strip351Box1, strip351Box1_checked⟩]

end Sharp.Step15.CountPlacement
