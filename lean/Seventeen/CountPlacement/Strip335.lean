module

public import Seventeen.Cover.Strip335

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip335Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(67/168), (2/5)⟩, ⟨0, (1/2)⟩, strip335From0.certified 0 (by decide +kernel)⟩

def strip335Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(67/168), (2/5)⟩, ⟨(-1/2), 0⟩, strip335From0.certified 1 (by decide +kernel)⟩

def strip335Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(67/168), (2/5)⟩, ⟨0, (1/2)⟩, strip335From0.certified 2 (by decide +kernel)⟩

def strip335Box0 : CountCover :=
  ⟨⟨⟨(67/168), (2/5)⟩, ⟨(-2401/2000), (2866/3125)⟩, (3683/50000), (4753/5000), (8239/25000), (11671/25000), (3683/50000), (7243/100000), (53072277757/50000000000), ⟨(4896534361/10000000000), (1235751141/2500000000)⟩, ⟨(-2967038489541/5000000000000), (1770831385053/3906250000000)⟩⟩,
   [⟨⟨(67/168), (2/5)⟩, [strip335Cell0, strip335Cell1, strip335Cell2]⟩]⟩

theorem strip335Box0_checked : strip335Box0.check 17 = true := by decide +kernel

def strip335Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip335Box0, strip335Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
