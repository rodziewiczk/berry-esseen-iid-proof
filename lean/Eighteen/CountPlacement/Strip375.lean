module

public import Eighteen.Cover.Strip375

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip375Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(25/56), (47/105)⟩, ⟨(-1/2), 0⟩, strip375From0.certified 0 (by decide +kernel)⟩

def strip375Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(25/56), (47/105)⟩, ⟨0, (1/2)⟩, strip375From0.certified 1 (by decide +kernel)⟩

def strip375Box0 : CountCover :=
  ⟨⟨⟨(25/56), (47/105)⟩, ⟨(-21253/25000), (69181/100000)⟩, (3321/100000), (24467/25000), (15099/50000), (35467/100000), (3067/100000), (3321/100000), (533698671341/525000000000), ⟨(4971218181/10000000000), (2495502133/5000000000)⟩, ⟨(-53036906832649/125000000000000), (172641333063073/500000000000000)⟩⟩,
   [⟨⟨(25/56), (47/105)⟩, [strip375Cell0, strip375Cell1]⟩]⟩

theorem strip375Box0_checked : strip375Box0.check 18 = true := by decide +kernel

def strip375Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip375Box0, strip375Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
