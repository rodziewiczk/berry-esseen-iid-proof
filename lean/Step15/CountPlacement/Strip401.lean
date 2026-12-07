module

public import Step15.Cover.Strip401

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip401Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(401/840), (67/140)⟩, ⟨(-1/2), 0⟩, strip401From0.certified 0 (by decide +kernel)⟩

def strip401Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(401/840), (67/140)⟩, ⟨0, (1/2)⟩, strip401From0.certified 1 (by decide +kernel)⟩

def strip401Box0 : CountCover :=
  ⟨⟨⟨(401/840), (67/140)⟩, ⟨(-16249/25000), (28963/50000)⟩, (111/10000), (99113/100000), (1213/4000), (14453/50000), (1019/100000), (111/10000), (280772256287/280000000000), ⟨(2497440583/5000000000), (312675461/625000000)⟩, ⟨(-5080663565789/15625000000000), (9056019376943/31250000000000)⟩⟩,
   [⟨⟨(401/840), (67/140)⟩, [strip401Cell0, strip401Cell1]⟩]⟩

theorem strip401Box0_checked : strip401Box0.check 15 = true := by decide +kernel

def strip401Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip401Box0, strip401Box0_checked⟩]

end Sharp.Step15.CountPlacement
