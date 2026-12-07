module

public import Eighteen.Cover.Strip407

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip407Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(407/840), (17/35)⟩, ⟨0, (1/2)⟩, strip407From0.certified 0 (by decide +kernel)⟩

def strip407Cell1 : CountRectangle :=
  ⟨1, 9, ⟨(407/840), (17/35)⟩, ⟨(-1/2), 0⟩, strip407From0.certified 1 (by decide +kernel)⟩

def strip407Cell2 : CountRectangle :=
  ⟨2, 9, ⟨(242810247108943/500000000000000), (17/35)⟩, ⟨0, (1/2)⟩, strip407From0.certified 2 (by decide +kernel)⟩

def strip407Box0 : CountCover :=
  ⟨⟨⟨(407/840), (17/35)⟩, ⟨(-5627/10000), (51777/100000)⟩, (9/5000), (49937/50000), (7367/25000), (25799/100000), (17/10000), (9/5000), (35042877563/35000000000), ⟨(4997604301/10000000000), (1249739769/2500000000)⟩, ⟨(-7032285680163/25000000000000), (64707776019513/250000000000000)⟩⟩,
   [⟨⟨(407/840), (242810247108943/500000000000000)⟩, [strip407Cell0, strip407Cell1]⟩,
    ⟨⟨(242810247108943/500000000000000), (17/35)⟩, [strip407Cell0, strip407Cell1, strip407Cell2]⟩]⟩

theorem strip407Box0_checked : strip407Box0.check 18 = true := by decide +kernel

def strip407Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip407Box0, strip407Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
