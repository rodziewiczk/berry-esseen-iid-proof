module

public import Step16.Cover.Strip401

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip401Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(401/840), (67/140)⟩, ⟨0, (1/2)⟩, strip401From0.certified 0 (by decide +kernel)⟩

def strip401Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(401/840), (67/140)⟩, ⟨(-1/2), 0⟩, strip401From0.certified 1 (by decide +kernel)⟩

def strip401Box0 : CountCover :=
  ⟨⟨⟨(401/840), (67/140)⟩, ⟨(-7971/12500), (56817/100000)⟩, (243/25000), (3102/3125), (15013/50000), (28389/100000), (449/50000), (243/25000), (280772256287/280000000000), ⟨(2497440583/5000000000), (78148171/156250000)⟩, ⟨(-622919071041/1953125000000), (4440144631707/15625000000000)⟩⟩,
   [⟨⟨(401/840), (67/140)⟩, [strip401Cell0, strip401Cell1]⟩]⟩

theorem strip401Box0_checked : strip401Box0.check 16 = true := by decide +kernel

def strip401Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip401Box0, strip401Box0_checked⟩]

end Sharp.Step16.CountPlacement
