module

public import Eighteen.Cover.Strip372

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip372Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(31/70), (373/840)⟩, ⟨(-1/2), 0⟩, strip372From0.certified 0 (by decide +kernel)⟩

def strip372Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(31/70), (373/840)⟩, ⟨0, (1/2)⟩, strip372From0.certified 1 (by decide +kernel)⟩

def strip372Box0 : CountCover :=
  ⟨⟨⟨(31/70), (373/840)⟩, ⟨(-43779/50000), (70733/100000)⟩, (1807/50000), (48843/50000), (15157/50000), (9077/25000), (67/2000), (1807/50000), (76419194507/75000000000), ⟨(2483619807/5000000000), (1247189613/2500000000)⟩, ⟨(-54600714067527/125000000000000), (88217462896329/250000000000000)⟩⟩,
   [⟨⟨(31/70), (373/840)⟩, [strip372Cell0, strip372Cell1]⟩]⟩

theorem strip372Box0_checked : strip372Box0.check 18 = true := by decide +kernel

def strip372Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip372Box0, strip372Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
