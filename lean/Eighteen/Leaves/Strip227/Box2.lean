module

public import Eighteen.CountPlacement.Strip227

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip227

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input8 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨5, (227/840), (19/70), 0, (98279947/2000000000), (18866880603/10000000000), (20000000000000000000/330170410571903233563), 2⟩],
   [⟨5, (227/840), (19/70), (1/2), (5521392809/10000000000), (18866880603/10000000000), (107500000000000000000/330170410571903233563), 3⟩],
   (2123402108317553838789/1544863883401262500000)⟩

theorem checked8 : input8.check 18 strip227Cell8 strip227Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip227Box2.domain 18)
  | 8 => some ⟨strip227Cell8, input8.certify checked8⟩
  | _ => none

theorem covers2 : strip227Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip227
