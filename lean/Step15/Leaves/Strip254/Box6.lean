module

public import Step15.CountPlacement.Strip254

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip254

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input93 : CountLeafInput :=
  ⟨(47/64),
   [(5/4)],
   [⟨5, (127/420), (17/56), (-3/4), (-721156501/1000000000), (8903984003/5000000000), (-21250000000000000000000/124655776020239132748583), 2⟩],
   [⟨5, (127/420), (17/56), (-1/2), (-4525054729/10000000000), (8903984003/5000000000), (-3750000000000000000000/124655776020239132748583), 2⟩],
   (-38475270952361216717411735316347474607005330167437/227931215844045593126757812500000000000000000000000)⟩

theorem checked93 : input93.check 15 strip254Cell93 strip254Box6.domain := by decide +kernel

def lookup6 : ℕ → Option (CertifiedRectangle strip254Box6.domain 15)
  | 93 => some ⟨strip254Cell93, input93.certify checked93⟩
  | _ => none

theorem covers6 : strip254Box6.checkLeaves lookup6 := by decide +kernel

end Sharp.Step15.Leaves.Strip254
