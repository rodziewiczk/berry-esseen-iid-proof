module

public import Step16.Cover.Strip335

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip335Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(67/168), (2/5)⟩, ⟨(-1/2), 0⟩, strip335From0.certified 0 (by decide +kernel)⟩

def strip335Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(67/168), (2/5)⟩, ⟨0, (1/2)⟩, strip335From0.certified 1 (by decide +kernel)⟩

def strip335Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(67/168), (2/5)⟩, ⟨(-1/2), 0⟩, strip335From0.certified 2 (by decide +kernel)⟩

def strip335Box0 : CountCover :=
  ⟨⟨⟨(67/168), (2/5)⟩, ⟨(-12391/10000), (23701/25000)⟩, (3937/50000), (2951/3125), (34003/100000), (23917/50000), (3937/50000), (7733/100000), (53072277757/50000000000), ⟨(4896534361/10000000000), (494895191/1000000000)⟩, ⟨(-6132246311681/10000000000000), (11729510921891/25000000000000)⟩⟩,
   [⟨⟨(67/168), (2/5)⟩, [strip335Cell0, strip335Cell1, strip335Cell2]⟩]⟩

theorem strip335Box0_checked : strip335Box0.check 16 = true := by decide +kernel

def strip335Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip335Box0, strip335Box0_checked⟩]

end Sharp.Step16.CountPlacement
