module

public import Step16.CountPlacement.Strip401

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip401

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨7, (401/840), (803/1680), 0, 0, (19980588653/10000000000), (-34000000000/104898090423), 2⟩, ⟨7, (803/1680), (67/140), 0, 0, (4995406053/2500000000), (-2875000000/8741960591), 2⟩],
   [⟨7, (401/840), (67/140), (1/2), (1293003047/2500000000), (4995406053/2500000000), (-687500000/8741960591), 2⟩],
   (-17897091035894587157649374909210213/82336314393061233865966796875000000)⟩

theorem checked0 : input0.check 16 strip401Cell0 strip401Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(53/64),
   [1],
   [⟨8, (401/840), (67/140), (-1/2), (-1241749321/2500000000), (4995406053/2500000000), (-687500000/8741960591), 2⟩],
   [⟨8, (401/840), (67/140), 0, (45267127/2500000000), (4995406053/2500000000), (8000000000000000000000/46623789828011655947457), 2⟩],
   (15623710081228057473/34347417405526328125)⟩

theorem checked1 : input1.check 16 strip401Cell1 strip401Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip401Box0.domain 16)
  | 0 => some ⟨strip401Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip401Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip401Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip401
