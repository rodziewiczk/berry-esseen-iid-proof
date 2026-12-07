module

public import Seventeen.Cover.Strip340

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip340Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(17/42), (341/840)⟩, ⟨0, (1/2)⟩, strip340From0.certified 0 (by decide +kernel)⟩

def strip340Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(17/42), (341/840)⟩, ⟨(-1/2), 0⟩, strip340From0.certified 1 (by decide +kernel)⟩

def strip340Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(17/42), (341/840)⟩, ⟨0, (1/2)⟩, strip340From0.certified 2 (by decide +kernel)⟩

def strip340Box0 : CountCover :=
  ⟨⟨⟨(17/42), (341/840)⟩, ⟨(-57909/50000), (88947/100000)⟩, (679/10000), (2981/3125), (32561/100000), (45393/100000), (6789/100000), (679/10000), (4427624827181/4200000000000), ⟨(2454229539/5000000000), (4951254013/10000000000)⟩, ⟨(-286722168638817/500000000000000), (440399190694311/1000000000000000)⟩⟩,
   [⟨⟨(17/42), (341/840)⟩, [strip340Cell0, strip340Cell1, strip340Cell2]⟩]⟩

theorem strip340Box0_checked : strip340Box0.check 17 = true := by decide +kernel

def strip340Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip340Box0, strip340Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
