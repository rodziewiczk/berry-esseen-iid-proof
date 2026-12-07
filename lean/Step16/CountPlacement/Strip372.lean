module

public import Step16.Cover.Strip372

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip372Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(31/70), (373/840)⟩, ⟨(-1/2), 0⟩, strip372From0.certified 0 (by decide +kernel)⟩

def strip372Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(31/70), (373/840)⟩, ⟨0, (1/2)⟩, strip372From0.certified 1 (by decide +kernel)⟩

def strip372Box0 : CountCover :=
  ⟨⟨⟨(31/70), (373/840)⟩, ⟨(-45221/50000), (73213/100000)⟩, (1963/50000), (97209/100000), (15581/50000), (37507/100000), (3621/100000), (1963/50000), (76419194507/75000000000), ⟨(2483619807/5000000000), (4993226223/10000000000)⟩, ⟨(-225798683030283/500000000000000), (365569071464499/1000000000000000)⟩⟩,
   [⟨⟨(31/70), (373/840)⟩, [strip372Cell0, strip372Cell1]⟩]⟩

theorem strip372Box0_checked : strip372Box0.check 16 = true := by decide +kernel

def strip372Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip372Box0, strip372Box0_checked⟩]

end Sharp.Step16.CountPlacement
