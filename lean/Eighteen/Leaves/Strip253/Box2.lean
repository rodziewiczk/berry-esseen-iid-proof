module

public import Eighteen.CountPlacement.Strip253

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip253

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input11 : CountLeafInput :=
  ⟨(3/4),
   [(3/2)],
   [⟨6, (253/840), (127/420), (-1/2), (-4502001563/10000000000), (9742998533/5000000000), (10000000000000000000/341004948690948841453), 2⟩],
   [⟨6, (253/840), (127/420), 0, (53770321/625000000), (9742998533/5000000000), (97500000000000000000/341004948690948841453), 3⟩],
   (42327351993474380133/37028901167183750000)⟩

theorem checked11 : input11.check 18 strip253Cell11 strip253Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip253Box2.domain 18)
  | 11 => some ⟨strip253Cell11, input11.certify checked11⟩
  | _ => none

theorem covers2 : strip253Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip253
