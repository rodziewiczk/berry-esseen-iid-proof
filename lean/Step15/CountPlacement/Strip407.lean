module

public import Step15.Cover.Strip407

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip407Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(407/840), (17/35)⟩, ⟨(-1/2), 0⟩, strip407From0.certified 0 (by decide +kernel)⟩

def strip407Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(407/840), (17/35)⟩, ⟨0, (1/2)⟩, strip407From0.certified 1 (by decide +kernel)⟩

def strip407Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(407/840), (17/35)⟩, ⟨(-1/2), 0⟩, strip407From0.certified 2 (by decide +kernel)⟩

def strip407Box0 : CountCover :=
  ⟨⟨⟨(407/840), (17/35)⟩, ⟨(-59053/100000), (54321/100000)⟩, (67/12500), (2489/2500), (30159/100000), (26931/100000), (249/50000), (67/12500), (35042877563/35000000000), ⟨(4997604301/10000000000), (5001532283/10000000000)⟩, ⟨(-295355485907999/1000000000000000), (271688235144843/1000000000000000)⟩⟩,
   [⟨⟨(407/840), (17/35)⟩, [strip407Cell0, strip407Cell1, strip407Cell2]⟩]⟩

theorem strip407Box0_checked : strip407Box0.check 15 = true := by decide +kernel

def strip407Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip407Box0, strip407Box0_checked⟩]

end Sharp.Step15.CountPlacement
