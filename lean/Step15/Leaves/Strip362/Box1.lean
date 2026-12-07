module

public import Step15.CountPlacement.Strip362

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip362

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input3 : CountLeafInput :=
  ⟨(49/64),
   [1],
   [⟨7, (181/420), (121/280), (-1/2), (-4872411927/10000000000), (9592876423/5000000000), (9765625000000000000/1049220858808008851643), 2⟩],
   [⟨7, (181/420), (121/280), 0, (191709767/5000000000), (9592876423/5000000000), (283203125000000000000/1049220858808008851643), 3⟩],
   (217438204329025779939/357037779497815000000)⟩

theorem checked3 : input3.check 15 strip362Cell3 strip362Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip362Box1.domain 15)
  | 3 => some ⟨strip362Cell3, input3.certify checked3⟩
  | _ => none

theorem covers1 : strip362Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip362
