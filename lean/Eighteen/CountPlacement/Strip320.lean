module

public import Eighteen.Cover.Strip320

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip320Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(8/21), (107/280)⟩, ⟨0, (1/2)⟩, strip320From0.certified 0 (by decide +kernel)⟩

def strip320Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(8/21), (107/280)⟩, ⟨(-1/2), 0⟩, strip320From0.certified 1 (by decide +kernel)⟩

def strip320Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(8/21), (107/280)⟩, ⟨0, (1/2)⟩, strip320From0.certified 2 (by decide +kernel)⟩

def strip320Box0 : CountCover :=
  ⟨⟨⟨(8/21), (107/280)⟩, ⟨(-25781/20000), (97183/100000)⟩, (4307/50000), (5919/6250), (2083/6250), (49289/100000), (4307/50000), (8027/100000), (3041267037127/2800000000000), ⟨(242810453/500000000), (2454054041/5000000000)⟩, ⟨(-63267967231021/100000000000000), (238492333866503/500000000000000)⟩⟩,
   [⟨⟨(8/21), (107/280)⟩, [strip320Cell0, strip320Cell1, strip320Cell2]⟩]⟩

theorem strip320Box0_checked : strip320Box0.check 18 = true := by decide +kernel

def strip320Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip320Box0, strip320Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
