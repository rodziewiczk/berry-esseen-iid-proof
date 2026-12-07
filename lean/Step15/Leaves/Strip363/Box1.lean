module

public import Step15.CountPlacement.Strip363

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip363

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input3 : CountLeafInput :=
  ⟨(49/64),
   [1],
   [⟨7, (121/280), (13/30), (-1/2), (-4887568363/10000000000), (4798003057/2500000000), 0, 2⟩],
   [⟨7, (121/280), (13/30), 0, (35981331/1000000000), (4798003057/2500000000), (25000000000000000/95960061153888633), 3⟩],
   (109151475793286549/180501904274312500)⟩

theorem checked3 : input3.check 15 strip363Cell3 strip363Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip363Box1.domain 15)
  | 3 => some ⟨strip363Cell3, input3.certify checked3⟩
  | _ => none

theorem covers1 : strip363Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip363
