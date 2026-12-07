module

public import Step16.Cover.Strip407

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip407Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(407/840), (17/35)⟩, ⟨0, (1/2)⟩, strip407From0.certified 0 (by decide +kernel)⟩

def strip407Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(407/840), (17/35)⟩, ⟨(-1/2), 0⟩, strip407From0.certified 1 (by decide +kernel)⟩

def strip407Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(407/840), (17/35)⟩, ⟨0, (1/2)⟩, strip407From0.certified 2 (by decide +kernel)⟩

def strip407Box0 : CountCover :=
  ⟨⟨⟨(407/840), (17/35)⟩, ⟨(-7239/12500), (13319/25000)⟩, (101/25000), (99687/100000), (934/3125), (26493/100000), (189/50000), (101/25000), (35042877563/35000000000), ⟨(4997604301/10000000000), (5000484161/10000000000)⟩, ⟨(-36198504841479/125000000000000), (66601448540359/250000000000000)⟩⟩,
   [⟨⟨(407/840), (17/35)⟩, [strip407Cell0, strip407Cell1, strip407Cell2]⟩]⟩

theorem strip407Box0_checked : strip407Box0.check 16 = true := by decide +kernel

def strip407Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip407Box0, strip407Box0_checked⟩]

end Sharp.Step16.CountPlacement
