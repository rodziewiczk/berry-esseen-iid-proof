module

public import Eighteen.Cover.Strip340

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip340Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(17/42), (341/840)⟩, ⟨(-1/2), 0⟩, strip340From0.certified 0 (by decide +kernel)⟩

def strip340Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(17/42), (341/840)⟩, ⟨0, (1/2)⟩, strip340From0.certified 1 (by decide +kernel)⟩

def strip340Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(17/42), (341/840)⟩, ⟨(-1/2), 0⟩, strip340From0.certified 2 (by decide +kernel)⟩

def strip340Box0 : CountCover :=
  ⟨⟨⟨(17/42), (341/840)⟩, ⟨(-22663/20000), (17389/20000)⟩, (3247/50000), (95821/100000), (31839/100000), (1783/4000), (81/1250), (3247/50000), (4427624827181/4200000000000), ⟨(2454229539/5000000000), (1932559/3906250)⟩, ⟨(-43797584617/78125000000), (33605268451/78125000000)⟩⟩,
   [⟨⟨(17/42), (341/840)⟩, [strip340Cell0, strip340Cell1, strip340Cell2]⟩]⟩

theorem strip340Box0_checked : strip340Box0.check 18 = true := by decide +kernel

def strip340Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip340Box0, strip340Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
