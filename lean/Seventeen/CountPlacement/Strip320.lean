module

public import Seventeen.Cover.Strip320

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip320Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(8/21), (107/280)⟩, ⟨(-1/2), 0⟩, strip320From0.certified 0 (by decide +kernel)⟩

def strip320Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(8/21), (107/280)⟩, ⟨0, (1/2)⟩, strip320From0.certified 1 (by decide +kernel)⟩

def strip320Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(8/21), (107/280)⟩, ⟨(-1/2), 0⟩, strip320From0.certified 2 (by decide +kernel)⟩

def strip320Box0 : CountCover :=
  ⟨⟨⟨(8/21), (107/280)⟩, ⟨(-132919/100000), (20071/20000)⟩, (4613/50000), (23509/25000), (34449/100000), (50417/100000), (4613/50000), (8577/100000), (3041267037127/2800000000000), ⟨(242810453/500000000), (39317111/80000000)⟩, ⟨(-5225991077009/8000000000000), (789133734881/1600000000000)⟩⟩,
   [⟨⟨(8/21), (107/280)⟩, [strip320Cell0, strip320Cell1, strip320Cell2]⟩]⟩

theorem strip320Box0_checked : strip320Box0.check 17 = true := by decide +kernel

def strip320Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip320Box0, strip320Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
