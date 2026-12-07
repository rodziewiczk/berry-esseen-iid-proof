module

public import Eighteen.Cover.Strip401

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip401Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(401/840), (67/140)⟩, ⟨0, (1/2)⟩, strip401From0.certified 0 (by decide +kernel)⟩

def strip401Cell1 : CountRectangle :=
  ⟨1, 9, ⟨(401/840), (67/140)⟩, ⟨(-1/2), 0⟩, strip401From0.certified 1 (by decide +kernel)⟩

def strip401Box0 : CountCover :=
  ⟨⟨⟨(401/840), (67/140)⟩, ⟨(-30999/50000), (55227/100000)⟩, (3/400), (99489/100000), (29559/100000), (27677/100000), (349/50000), (3/400), (280772256287/280000000000), ⟨(2497440583/5000000000), (1249893703/2500000000)⟩, ⟨(-38745454899297/125000000000000), (69027879535581/250000000000000)⟩⟩,
   [⟨⟨(401/840), (67/140)⟩, [strip401Cell0, strip401Cell1]⟩]⟩

theorem strip401Box0_checked : strip401Box0.check 18 = true := by decide +kernel

def strip401Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip401Box0, strip401Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
