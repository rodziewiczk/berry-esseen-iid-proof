module

public import Step16.CountPlacement.Strip282

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip282

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input17 : CountLeafInput :=
  ⟨(47/64),
   [(3/2)],
   [⟨6, (47/140), (283/840), (-1/2), (-1141803993/2500000000), (18906081279/10000000000), (8984375000000000000/155088948000038772237), 2⟩],
   [⟨6, (47/140), (283/840), 0, (408345977/5000000000), (18906081279/10000000000), (50000000000000000000/155088948000038772237), 3⟩],
   (110758120424486689/107508287809328125)⟩

theorem checked17 : input17.check 16 strip282Cell17 strip282Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip282Box3.domain 16)
  | 17 => some ⟨strip282Cell17, input17.certify checked17⟩
  | _ => none

theorem covers3 : strip282Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step16.Leaves.Strip282
