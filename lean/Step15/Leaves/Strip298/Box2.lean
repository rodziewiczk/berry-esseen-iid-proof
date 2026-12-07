module

public import Step15.CountPlacement.Strip298

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip298

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input32 : CountLeafInput :=
  ⟨(23/32),
   [(3/2)],
   [⟨6, (149/420), (299/840), (-1/2), (-4547640507/10000000000), (148351027/80000000), (4882812500000000000/56339908257017587587), 2⟩],
   [⟨6, (149/420), (299/840), 0, (860290393/10000000000), (148351027/80000000), (180664062500000000000/507059174313158288283), 3⟩],
   (28487806281703231659/29721497810234000000)⟩

theorem checked32 : input32.check 15 strip298Cell32 strip298Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip298Box2.domain 15)
  | 32 => some ⟨strip298Cell32, input32.certify checked32⟩
  | _ => none

theorem covers2 : strip298Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip298
