module

public import Seventeen.Cover.Strip323

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip323Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(323/840), (27/70)⟩, ⟨(-1/2), 0⟩, strip323From0.certified 0 (by decide +kernel)⟩

def strip323Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(323/840), (27/70)⟩, ⟨0, (1/2)⟩, strip323From0.certified 1 (by decide +kernel)⟩

def strip323Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(323/840), (27/70)⟩, ⟨(-1/2), 0⟩, strip323From0.certified 2 (by decide +kernel)⟩

def strip323Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(323/840), (27/70)⟩, ⟨0, (1/2)⟩, strip323From0.certified 3 (by decide +kernel)⟩

def strip323Box0 : CountCover :=
  ⟨⟨⟨(323/840), (27/70)⟩, ⟨(-65167/50000), (19719/20000)⟩, (8839/100000), (23561/25000), (8527/25000), (49683/100000), (8839/100000), (4159/50000), (47287550759/43750000000), ⟨(4864825273/10000000000), (2460376939/5000000000)⟩, ⟨(-160335383983813/250000000000000), (48516172860141/100000000000000)⟩⟩,
   [⟨⟨(323/840), (27/70)⟩, [strip323Cell0, strip323Cell1, strip323Cell2, strip323Cell3]⟩]⟩

theorem strip323Box0_checked : strip323Box0.check 17 = true := by decide +kernel

def strip323Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip323Box0, strip323Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
