module

public import Step16.Cover.Strip320

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip320Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(8/21), (107/280)⟩, ⟨(1/4), (1/2)⟩, strip320From0.certified 0 (by decide +kernel)⟩

def strip320Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(8/21), (107/280)⟩, ⟨(-1/2), 0⟩, strip320From0.certified 1 (by decide +kernel)⟩

def strip320Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(8/21), (107/280)⟩, ⟨0, (1/4)⟩, strip320From0.certified 2 (by decide +kernel)⟩

def strip320Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(8/21), (107/280)⟩, ⟨(1/4), (1/2)⟩, strip320From0.certified 3 (by decide +kernel)⟩

def strip320Cell4 : CountRectangle :=
  ⟨4, 7, ⟨(8/21), (107/280)⟩, ⟨(-1/2), 0⟩, strip320From0.certified 4 (by decide +kernel)⟩

def strip320Box0 : CountCover :=
  ⟨⟨⟨(8/21), (107/280)⟩, ⟨(-154969/100000), (11813/10000)⟩, (12353/100000), (91863/100000), (39491/100000), (55947/100000), (12353/100000), (2281/20000), (3041267037127/2800000000000), ⟨(242810453/500000000), (4937917769/10000000000)⟩, ⟨(-765224178744161/1000000000000000), (58331622605197/100000000000000)⟩⟩,
   [⟨⟨(8/21), (107/280)⟩, [strip320Cell0, strip320Cell1, strip320Cell2, strip320Cell3, strip320Cell4]⟩]⟩

theorem strip320Box0_checked : strip320Box0.check 16 = true := by decide +kernel

def strip320Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip320Box0, strip320Box0_checked⟩]

end Sharp.Step16.CountPlacement
