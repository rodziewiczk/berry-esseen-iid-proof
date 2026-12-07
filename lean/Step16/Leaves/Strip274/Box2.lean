module

public import Step16.CountPlacement.Strip274

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip274

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input32 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨5, (137/420), (55/168), 0, (12659893/10000000000), (1877030269/1000000000), (-1562500000/12318011139), 2⟩],
   [⟨5, (137/420), (55/168), (1/2), (2532950393/5000000000), (1877030269/1000000000), (55000000000000000000000/394176356532098544089133), 2⟩],
   (16476635000000/30294233131223)⟩

theorem checked32 : input32.check 16 strip274Cell32 strip274Box2.domain := by decide +kernel

def input33 : CountLeafInput :=
  ⟨(45/64),
   [(3/2)],
   [⟨6, (137/420), (55/168), (-1/2), (-1073009367/2500000000), (1877030269/1000000000), (55000000000000000000000/394176356532098544089133), 2⟩],
   [⟨6, (137/420), (55/168), 0, (595072667/5000000000), (1877030269/1000000000), (160000000000000000000000/394176356532098544089133), 3⟩],
   (165836147618594630709/151471165656115000000)⟩

theorem checked33 : input33.check 16 strip274Cell33 strip274Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip274Box2.domain 16)
  | 32 => some ⟨strip274Cell32, input32.certify checked32⟩
  | 33 => some ⟨strip274Cell33, input33.certify checked33⟩
  | _ => none

theorem covers2 : strip274Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip274
