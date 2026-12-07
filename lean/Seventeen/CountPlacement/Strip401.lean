module

public import Seventeen.Cover.Strip401

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip401Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(401/840), (67/140)⟩, ⟨(-1/2), 0⟩, strip401From0.certified 0 (by decide +kernel)⟩

def strip401Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(401/840), (67/140)⟩, ⟨0, (1/2)⟩, strip401From0.certified 1 (by decide +kernel)⟩

def strip401Box0 : CountCover :=
  ⟨⟨⟨(401/840), (67/140)⟩, ⟨(-7849/12500), (27969/50000)⟩, (427/50000), (99387/100000), (5953/20000), (7/25), (99/12500), (427/50000), (280772256287/280000000000), ⟨(2497440583/5000000000), (200017267/400000000)⟩, ⟨(-1569935528683/5000000000000), (5594282940723/20000000000000)⟩⟩,
   [⟨⟨(401/840), (67/140)⟩, [strip401Cell0, strip401Cell1]⟩]⟩

theorem strip401Box0_checked : strip401Box0.check 17 = true := by decide +kernel

def strip401Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip401Box0, strip401Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
