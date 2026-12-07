module

public import Eighteen.Cover.Strip335

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip335Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(67/168), (2/5)⟩, ⟨(-1/2), 0⟩, strip335From0.certified 0 (by decide +kernel)⟩

def strip335Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(67/168), (2/5)⟩, ⟨0, (1/2)⟩, strip335From0.certified 1 (by decide +kernel)⟩

def strip335Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(67/168), (2/5)⟩, ⟨(-1/2), 0⟩, strip335From0.certified 2 (by decide +kernel)⟩

def strip335Box0 : CountCover :=
  ⟨⟨⟨(67/168), (2/5)⟩, ⟨(-469/400), (89483/100000)⟩, (6999/100000), (95539/100000), (6431/20000), (45747/100000), (6999/100000), (6899/100000), (53072277757/50000000000), ⟨(4896534361/10000000000), (1234626293/2500000000)⟩, ⟨(-579039731417/1000000000000), (110478064576519/250000000000000)⟩⟩,
   [⟨⟨(67/168), (2/5)⟩, [strip335Cell0, strip335Cell1, strip335Cell2]⟩]⟩

theorem strip335Box0_checked : strip335Box0.check 18 = true := by decide +kernel

def strip335Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip335Box0, strip335Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
