module

public import Step16.Cover.Strip382

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip382Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(191/420), (383/840)⟩, ⟨(-1/2), 0⟩, strip382From0.certified 0 (by decide +kernel)⟩

def strip382Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(191/420), (383/840)⟩, ⟨0, (1/2)⟩, strip382From0.certified 1 (by decide +kernel)⟩

def strip382Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(191/420), (383/840)⟩, ⟨(-1/2), 0⟩, strip382From0.certified 2 (by decide +kernel)⟩

def strip382Box0 : CountCover :=
  ⟨⟨⟨(191/420), (383/840)⟩, ⟨(-81431/100000), (2113/3125)⟩, (361/12500), (48961/50000), (30681/100000), (4309/12500), (1319/50000), (361/12500), (607016508473/600000000000), ⟨(2489746547/5000000000), (499864789/1000000000)⟩, ⟨(-40704489633059/100000000000000), (1056214299157/3125000000000)⟩⟩,
   [⟨⟨(191/420), (383/840)⟩, [strip382Cell0, strip382Cell1, strip382Cell2]⟩]⟩

theorem strip382Box0_checked : strip382Box0.check 16 = true := by decide +kernel

def strip382Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip382Box0, strip382Box0_checked⟩]

end Sharp.Step16.CountPlacement
