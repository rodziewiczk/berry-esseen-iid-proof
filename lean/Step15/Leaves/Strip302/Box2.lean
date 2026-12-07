module

public import Step15.CountPlacement.Strip302

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip302

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input10 : CountLeafInput :=
  ⟨(47/64),
   [(3/2)],
   [⟨6, (151/420), (101/280), (-1/2), (-4658259637/10000000000), (18598366453/10000000000), (19531250000000000000/406839266220821467131), 2⟩],
   [⟨6, (151/420), (101/280), 0, (705164373/10000000000), (18598366453/10000000000), (42968750000000000000/135613088740273822377), 3⟩],
   (181261454259808023381/194914680570593000000)⟩

theorem checked10 : input10.check 15 strip302Cell10 strip302Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip302Box2.domain 15)
  | 10 => some ⟨strip302Cell10, input10.certify checked10⟩
  | _ => none

theorem covers2 : strip302Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip302
