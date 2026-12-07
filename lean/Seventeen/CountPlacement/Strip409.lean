module

public import Seventeen.Cover.Strip409

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip409Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(409/840), (41/84)⟩, ⟨0, (1/2)⟩, strip409From0.certified 0 (by decide +kernel)⟩

def strip409Cell1 : CountRectangle :=
  ⟨1, 9, ⟨(409/840), (41/84)⟩, ⟨(-1/2), 0⟩, strip409From0.certified 1 (by decide +kernel)⟩

def strip409Box0 : CountCover :=
  ⟨⟨⟨(409/840), (41/84)⟩, ⟨(-13757/25000), (41/80)⟩, (51/50000), (24981/25000), (29639/100000), (3183/12500), (97/100000), (51/50000), (210178630489/210000000000), ⟨(4998284853/10000000000), (49991827/100000000)⟩, ⟨(-687737564039/2500000000000), (2049664907/8000000000)⟩⟩,
   [⟨⟨(409/840), (41/84)⟩, [strip409Cell0, strip409Cell1]⟩]⟩

theorem strip409Box0_checked : strip409Box0.check 17 = true := by decide +kernel

def strip409Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip409Box0, strip409Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
