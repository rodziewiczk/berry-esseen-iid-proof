module

public import Eighteen.Cover.Strip382

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip382Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(191/420), (383/840)⟩, ⟨(-1/2), 0⟩, strip382From0.certified 0 (by decide +kernel)⟩

def strip382Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(191/420), (383/840)⟩, ⟨0, (1/2)⟩, strip382From0.certified 1 (by decide +kernel)⟩

def strip382Cell2 : CountRectangle :=
  ⟨2, 9, ⟨(191/420), (383/840)⟩, ⟨(-1/2), 0⟩, strip382From0.certified 2 (by decide +kernel)⟩

def strip382Box0 : CountCover :=
  ⟨⟨⟨(191/420), (383/840)⟩, ⟨(-79029/100000), (13107/20000)⟩, (2629/100000), (12287/12500), (14991/50000), (33449/100000), (151/6250), (2629/100000), (607016508473/600000000000), ⟨(2489746547/5000000000), (2497600663/5000000000)⟩, ⟨(-197382882796227/500000000000000), (32736051889941/100000000000000)⟩⟩,
   [⟨⟨(191/420), (383/840)⟩, [strip382Cell0, strip382Cell1, strip382Cell2]⟩]⟩

theorem strip382Box0_checked : strip382Box0.check 18 = true := by decide +kernel

def strip382Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip382Box0, strip382Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
