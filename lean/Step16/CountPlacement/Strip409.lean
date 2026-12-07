module

public import Step16.Cover.Strip409

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip409Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(409/840), (41/84)⟩, ⟨(-1/2), 0⟩, strip409From0.certified 0 (by decide +kernel)⟩

def strip409Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(409/840), (41/84)⟩, ⟨0, (1/2)⟩, strip409From0.certified 1 (by decide +kernel)⟩

def strip409Box0 : CountCover :=
  ⟨⟨⟨(409/840), (41/84)⟩, ⟨(-55917/100000), (52069/100000)⟩, (11/5000), (24957/25000), (29847/100000), (1033/4000), (207/100000), (11/5000), (210178630489/210000000000), ⟨(4998284853/10000000000), (4999957767/10000000000)⟩, ⟨(-279582638457339/1000000000000000), (260342800969923/1000000000000000)⟩⟩,
   [⟨⟨(409/840), (41/84)⟩, [strip409Cell0, strip409Cell1]⟩]⟩

theorem strip409Box0_checked : strip409Box0.check 16 = true := by decide +kernel

def strip409Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip409Box0, strip409Box0_checked⟩]

end Sharp.Step16.CountPlacement
