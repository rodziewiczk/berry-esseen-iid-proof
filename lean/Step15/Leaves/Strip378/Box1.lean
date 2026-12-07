module

public import Step15.CountPlacement.Strip378

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip378

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(53/64),
   [(3/2)],
   [⟨7, (9/20), (379/840), (-1/2), (-5039292499/10000000000), (19272427081/10000000000), (-9375000000000000000000/67453494769295836228013), 2⟩],
   [⟨7, (9/20), (379/840), 0, (17303113/2000000000), (19272427081/10000000000), (20312500000000000000/168633736957171735893), 2⟩],
   (39895000000/98503756263)⟩

theorem checked2 : input2.check 15 strip378Cell2 strip378Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨7, (9/20), (379/840), 0, (17303113/2000000000), (19272427081/10000000000), (20312500000000000000/168633736957171735893), 2⟩],
   [⟨7, (9/20), (379/840), (1/2), (5049827189/10000000000), (19272427081/10000000000), (64062500000000000000/168633736957171735893), 3⟩],
   (661726893402861007/1231296953287500000)⟩

theorem checked3 : input3.check 15 strip378Cell3 strip378Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip378Box1.domain 15)
  | 2 => some ⟨strip378Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip378Cell3, input3.certify checked3⟩
  | _ => none

theorem covers1 : strip378Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip378
