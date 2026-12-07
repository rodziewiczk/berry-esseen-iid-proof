module

public import Step16.CountPlacement.Strip302

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip302

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(67/64),
   [(-1/4), (331/256)],
   [⟨5, (151/420), (101/280), 0, (2266473/400000000), (19208310277/10000000000), (-4500000000/11204847661), 3⟩],
   [⟨5, (151/420), (101/280), (1/2), (2585567061/5000000000), (19208310277/10000000000), (-4750000000/33614542983), 2⟩],
   (-7238469801674262943788831412915664578235510710906513/12532004038075307790000000000000000000000000000000000)⟩

theorem checked0 : input0.check 16 strip302Cell0 strip302Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip302Box0.domain 16)
  | 0 => some ⟨strip302Cell0, input0.certify checked0⟩
  | _ => none

theorem covers0 : strip302Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip302
