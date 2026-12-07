module

public import Eighteen.Cover.Strip370

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip370Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(37/84), (220695550728653/500000000000000)⟩, ⟨0, (1/2)⟩, strip370From0.certified 0 (by decide +kernel)⟩

def strip370Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(37/84), (53/120)⟩, ⟨(-1/2), 0⟩, strip370From0.certified 1 (by decide +kernel)⟩

def strip370Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(37/84), (53/120)⟩, ⟨0, (1/2)⟩, strip370From0.certified 2 (by decide +kernel)⟩

def strip370Box0 : CountCover :=
  ⟨⟨⟨(37/84), (53/120)⟩, ⟨(-44619/50000), (897/1250)⟩, (119/3125), (48783/50000), (6079/20000), (36869/100000), (3539/100000), (119/3125), (38271769693/37500000000), ⟨(4964442729/10000000000), (2493555583/5000000000)⟩, ⟨(-111259956557877/250000000000000), (2236719357951/6250000000000)⟩⟩,
   [⟨⟨(37/84), (220695550728653/500000000000000)⟩, [strip370Cell0, strip370Cell1, strip370Cell2]⟩,
    ⟨⟨(220695550728653/500000000000000), (53/120)⟩, [strip370Cell1, strip370Cell2]⟩]⟩

theorem strip370Box0_checked : strip370Box0.check 18 = true := by decide +kernel

def strip370Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip370Box0, strip370Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
