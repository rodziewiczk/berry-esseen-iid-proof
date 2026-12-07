module

public import Eighteen.CountPlacement.Strip250

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip250

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input12 : CountLeafInput :=
  ⟨(47/64),
   [(3/2)],
   [⟨6, (25/84), (251/840), (-1/2), (-1099548209/2500000000), (1942010057/1000000000), (53125000000000000000/849629400038386798523), 2⟩],
   [⟨6, (25/84), (251/840), 0, (251500873/2500000000), (1942010057/1000000000), (271875000000000000000/849629400038386798523), 3⟩],
   (28154190105645960069/24085225292500000000)⟩

theorem checked12 : input12.check 18 strip250Cell12 strip250Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip250Box2.domain 18)
  | 12 => some ⟨strip250Cell12, input12.certify checked12⟩
  | _ => none

theorem covers2 : strip250Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip250
