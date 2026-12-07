module

public import Step15.CountPlacement.Strip378

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip378

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(17/16),
   [],
   [⟨6, (9/20), (379/840), 0, (8067477/5000000000), (19272427081/10000000000), (-26875000000000000000000/67453494769295836228013), 3⟩],
   [⟨6, (9/20), (379/840), (1/2), (81537603/156250000), (19272427081/10000000000), (-9375000000000000000000/67453494769295836228013), 2⟩],
   (-314359688461644999829319348835717/808242734798094508000000000000000)⟩

theorem checked0 : input0.check 15 strip378Cell0 strip378Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨7, (9/20), (379/840), (-1/2), (-5039292499/10000000000), (19272427081/10000000000), (-9375000000000000000000/67453494769295836228013), 2⟩],
   [⟨7, (9/20), (379/840), 0, (17303113/2000000000), (19272427081/10000000000), (20312500000000000000/168633736957171735893), 2⟩],
   (28384940829476731/82086463552500000)⟩

theorem checked1 : input1.check 15 strip378Cell1 strip378Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip378Box0.domain 15)
  | 0 => some ⟨strip378Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip378Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip378Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip378
