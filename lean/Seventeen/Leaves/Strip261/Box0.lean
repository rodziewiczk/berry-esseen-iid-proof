module

public import Seventeen.CountPlacement.Strip261

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip261

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨5, (87/280), (131/420), (-1/2), (-4801132187/10000000000), (19101159871/10000000000), (-42125000000000000000000/100281089317714019654709), 3⟩],
   [⟨5, (87/280), (131/420), 0, (1643407/312500000), (19101159871/10000000000), (-15875000000000000000000/100281089317714019654709), 2⟩],
   (-3136788005191798496070138207942245082544020190347/5138684853956794770312500000000000000000000000000)⟩

theorem checked0 : input0.check 17 strip261Cell0 strip261Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip261Box0.domain 17)
  | 0 => some ⟨strip261Cell0, input0.certify checked0⟩
  | _ => none

theorem covers0 : strip261Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip261
