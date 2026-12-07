module

public import Eighteen.Cover.Strip360

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip360Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(3/7), (361/840)⟩, ⟨0, (1/2)⟩, strip360From0.certified 0 (by decide +kernel)⟩

def strip360Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(3/7), (361/840)⟩, ⟨(-1/2), 0⟩, strip360From0.certified 1 (by decide +kernel)⟩

def strip360Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(3/7), (361/840)⟩, ⟨0, (1/2)⟩, strip360From0.certified 2 (by decide +kernel)⟩

def strip360Box0 : CountCover :=
  ⟨⟨⟨(3/7), (361/840)⟩, ⟨(-6091/6250), (76841/100000)⟩, (1187/25000), (96973/100000), (15391/50000), (7907/20000), (2247/50000), (1187/25000), (2883850060979/2800000000000), ⟨(4948716593/10000000000), (622123867/1250000000)⟩, ⟨(-3789356473897/7812500000000), (47804620064147/125000000000000)⟩⟩,
   [⟨⟨(3/7), (361/840)⟩, [strip360Cell0, strip360Cell1, strip360Cell2]⟩]⟩

theorem strip360Box0_checked : strip360Box0.check 18 = true := by decide +kernel

def strip360Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip360Box0, strip360Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
