module

public import Step15.Cover.Strip409

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip409Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(409/840), (41/84)⟩, ⟨0, (1/2)⟩, strip409From0.certified 0 (by decide +kernel)⟩

def strip409Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(409/840), (41/84)⟩, ⟨(-1/2), 0⟩, strip409From0.certified 1 (by decide +kernel)⟩

def strip409Box0 : CountCover :=
  ⟨⟨⟨(409/840), (41/84)⟩, ⟨(-14259/25000), (531/1000)⟩, (11/3125), (99709/100000), (7527/25000), (5251/20000), (329/100000), (11/3125), (210178630489/210000000000), ⟨(4998284853/10000000000), (5000929347/10000000000)⟩, ⟨(-71308251558873/250000000000000), (2655493483257/10000000000000)⟩⟩,
   [⟨⟨(409/840), (41/84)⟩, [strip409Cell0, strip409Cell1]⟩]⟩

theorem strip409Box0_checked : strip409Box0.check 15 = true := by decide +kernel

def strip409Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip409Box0, strip409Box0_checked⟩]

end Sharp.Step15.CountPlacement
