module

public import Seventeen.Cover.Strip370

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip370Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(37/84), (53/120)⟩, ⟨0, (1/2)⟩, strip370From0.certified 0 (by decide +kernel)⟩

def strip370Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(37/84), (53/120)⟩, ⟨(-1/2), 0⟩, strip370From0.certified 1 (by decide +kernel)⟩

def strip370Box0 : CountCover :=
  ⟨⟨⟨(37/84), (53/120)⟩, ⟨(-45283/50000), (72891/100000)⟩, (987/25000), (97341/100000), (3847/12500), (1871/5000), (733/20000), (987/25000), (38271769693/37500000000), ⟨(4964442729/10000000000), (2494592027/5000000000)⟩, ⟨(-112962610758641/250000000000000), (181833307440057/500000000000000)⟩⟩,
   [⟨⟨(37/84), (53/120)⟩, [strip370Cell0, strip370Cell1]⟩]⟩

theorem strip370Box0_checked : strip370Box0.check 17 = true := by decide +kernel

def strip370Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip370Box0, strip370Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
