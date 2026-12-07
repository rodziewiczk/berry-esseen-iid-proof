module

public import Step15.CountPlacement.Strip290

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip290

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(75/64),
   [0],
   [⟨4, (29/84), (97/280), (1/4), (3203678281/10000000000), (2303610361/1250000000), (-662500000000000000000/1290021801899039176779), 3⟩],
   [⟨4, (29/84), (97/280), (1/2), (2933482039/5000000000), (2303610361/1250000000), (-162500000000000000000/430007267299679725593), 3⟩],
   (-220490272048800690236674240856660531217/203420535760925574125000000000000000000)⟩

theorem checked0 : input0.check 15 strip290Cell0 strip290Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨5, (29/84), (97/280), (-1/2), (-4947151027/10000000000), (2303610361/1250000000), (-162500000000000000000/430007267299679725593), 3⟩],
   [⟨5, (29/84), (83/240), 0, 0, (1842142661/1000000000), (-312500000000000000000/3070237768164650638481), 2⟩, ⟨5, (83/240), (97/280), 0, 0, (2303610361/1250000000), (-137500000000000000000/1290021801899039176779), 2⟩],
   (-2127054871418304531801111/3580201429392290104600000)⟩

theorem checked1 : input1.check 15 strip290Cell1 strip290Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip290Box0.domain 15)
  | 0 => some ⟨strip290Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip290Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip290Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip290
