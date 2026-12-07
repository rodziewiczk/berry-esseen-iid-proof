module

public import Seventeen.CountPlacement.Strip262

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip262

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨5, (131/420), (263/840), (-1/2), (-239851127/500000000), (597531737/312500000), (-34550000000000000000000/80308265435558349297801), 3⟩],
   [⟨5, (131/420), (263/840), 0, (45498083/10000000000), (597531737/312500000), (-13550000000000000000000/80308265435558349297801), 2⟩],
   (-1397178823085880077220173790508285649156092071123/2281132286646510745405273437500000000000000000000)⟩

theorem checked0 : input0.check 17 strip262Cell0 strip262Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip262Box0.domain 17)
  | 0 => some ⟨strip262Cell0, input0.certify checked0⟩
  | _ => none

theorem covers0 : strip262Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip262
