module

public import Step15.Cover.Strip382

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip382Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(191/420), (383/840)⟩, ⟨0, (1/2)⟩, strip382From0.certified 0 (by decide +kernel)⟩

def strip382Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(191/420), (383/840)⟩, ⟨(-1/2), 0⟩, strip382From0.certified 1 (by decide +kernel)⟩

def strip382Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(191/420), (383/840)⟩, ⟨0, (1/2)⟩, strip382From0.certified 2 (by decide +kernel)⟩

def strip382Box0 : CountCover :=
  ⟨⟨⟨(191/420), (383/840)⟩, ⟨(-8519/10000), (70861/100000)⟩, (1647/50000), (19517/20000), (6307/20000), (35859/100000), (59/2000), (1647/50000), (607016508473/600000000000), ⟨(2489746547/5000000000), (5002557419/10000000000)⟩, ⟨(-42616786652461/100000000000000), (354486221267759/1000000000000000)⟩⟩,
   [⟨⟨(191/420), (383/840)⟩, [strip382Cell0, strip382Cell1, strip382Cell2]⟩]⟩

theorem strip382Box0_checked : strip382Box0.check 15 = true := by decide +kernel

def strip382Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip382Box0, strip382Box0_checked⟩]

end Sharp.Step15.CountPlacement
