module

public import Step16.CountPlacement.Strip226

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip226

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input87 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨4, (113/420), (227/840), (-1/4), (-541958371/2500000000), (8881654511/5000000000), (-6025000000/18651474471), 3⟩],
   [⟨4, (113/420), (227/840), 0, (57149613/2000000000), (8881654511/5000000000), (-3400000000/18651474471), 2⟩],
   (-71066959337940935514805412127991309617/115813044446109887051816406250000000000)⟩

theorem checked87 : input87.check 16 strip226Cell87 strip226Box3.domain := by decide +kernel

def input88 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨4, (113/420), (227/840), 0, (57149613/2000000000), (8881654511/5000000000), (-3400000000/18651474471), 2⟩],
   [⟨4, (113/420), (227/840), (1/8), (384327539/2500000000), (8881654511/5000000000), (-2087500000/18651474471), 2⟩],
   (-34720497165110780271184209/74120348445510327713162500)⟩

theorem checked88 : input88.check 16 strip226Cell88 strip226Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip226Box3.domain 16)
  | 87 => some ⟨strip226Cell87, input87.certify checked87⟩
  | 88 => some ⟨strip226Cell88, input88.certify checked88⟩
  | _ => none

theorem covers3 : strip226Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step16.Leaves.Strip226
