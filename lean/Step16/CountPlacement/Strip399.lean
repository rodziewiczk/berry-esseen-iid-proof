module

public import Step16.Cover.Strip399

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip399Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(19/40), (10/21)⟩, ⟨0, (1/2)⟩, strip399From0.certified 0 (by decide +kernel)⟩

def strip399Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(19/40), (10/21)⟩, ⟨(-1/2), 0⟩, strip399From0.certified 1 (by decide +kernel)⟩

def strip399Box0 : CountCover :=
  ⟨⟨⟨(19/40), (10/21)⟩, ⟨(-13137/20000), (28989/50000)⟩, (1167/100000), (99123/100000), (30081/100000), (29067/100000), (537/50000), (1167/100000), (70238410737/70000000000), ⟨(624218261/1250000000), (625203069/1250000000)⟩, ⟨(-8213292717453/25000000000000), (18124011767241/62500000000000)⟩⟩,
   [⟨⟨(19/40), (10/21)⟩, [strip399Cell0, strip399Cell1]⟩]⟩

theorem strip399Box0_checked : strip399Box0.check 16 = true := by decide +kernel

def strip399Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip399Box0, strip399Box0_checked⟩]

end Sharp.Step16.CountPlacement
