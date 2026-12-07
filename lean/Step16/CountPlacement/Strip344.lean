module

public import Step16.Cover.Strip344

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip344Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(43/105), (23/56)⟩, ⟨(-1/2), 0⟩, strip344From0.certified 0 (by decide +kernel)⟩

def strip344Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(43/105), (23/56)⟩, ⟨0, (1/2)⟩, strip344From0.certified 1 (by decide +kernel)⟩

def strip344Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(43/105), (23/56)⟩, ⟨(-1/2), 0⟩, strip344From0.certified 2 (by decide +kernel)⟩

def strip344Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(1639288300469631/4000000000000000), (23/56)⟩, ⟨0, (1/2)⟩, strip344From0.certified 3 (by decide +kernel)⟩

def strip344Box0 : CountCover :=
  ⟨⟨⟨(43/105), (23/56)⟩, ⟨(-23097/20000), (22309/25000)⟩, (6801/100000), (95149/100000), (4137/12500), (11341/25000), (6709/100000), (6801/100000), (587296792963/560000000000), ⟨(1229364823/2500000000), (4962647341/10000000000)⟩, ⟨(-114622265635077/200000000000000), (110711699530369/250000000000000)⟩⟩,
   [⟨⟨(43/105), (1639288300469631/4000000000000000)⟩, [strip344Cell0, strip344Cell1, strip344Cell2]⟩,
    ⟨⟨(1639288300469631/4000000000000000), (23/56)⟩, [strip344Cell0, strip344Cell1, strip344Cell2, strip344Cell3]⟩]⟩

theorem strip344Box0_checked : strip344Box0.check 16 = true := by decide +kernel

def strip344Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip344Box0, strip344Box0_checked⟩]

end Sharp.Step16.CountPlacement
