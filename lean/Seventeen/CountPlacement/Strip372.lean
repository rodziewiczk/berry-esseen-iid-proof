module

public import Seventeen.Cover.Strip372

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip372Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(31/70), (373/840)⟩, ⟨0, (1/2)⟩, strip372From0.certified 0 (by decide +kernel)⟩

def strip372Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(31/70), (373/840)⟩, ⟨(-1/2), 0⟩, strip372From0.certified 1 (by decide +kernel)⟩

def strip372Box0 : CountCover :=
  ⟨⟨⟨(31/70), (373/840)⟩, ⟨(-1777/2000), (35919/50000)⟩, (3753/100000), (97471/100000), (15347/50000), (7373/20000), (347/10000), (3753/100000), (76419194507/75000000000), ⟨(2483619807/5000000000), (2495380623/5000000000)⟩, ⟨(-4434291367071/10000000000000), (89631576597537/250000000000000)⟩⟩,
   [⟨⟨(31/70), (373/840)⟩, [strip372Cell0, strip372Cell1]⟩]⟩

theorem strip372Box0_checked : strip372Box0.check 17 = true := by decide +kernel

def strip372Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip372Box0, strip372Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
