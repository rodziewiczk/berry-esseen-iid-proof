module

public import Step15.CountPlacement.Strip301

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip301

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input11 : CountLeafInput :=
  ⟨(47/64),
   [(3/2)],
   [⟨6, (43/120), (151/420), (-1/2), (-185280511/400000000), (18584930989/10000000000), (19531250000000000000/338787804530279857557), 2⟩],
   [⟨6, (43/120), (151/420), 0, (742463033/10000000000), (18584930989/10000000000), (332031250000000000000/1016363413590839572671), 3⟩],
   (2656175953762425051/2835107285725000000)⟩

theorem checked11 : input11.check 15 strip301Cell11 strip301Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip301Box2.domain 15)
  | 11 => some ⟨strip301Cell11, input11.certify checked11⟩
  | _ => none

theorem covers2 : strip301Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip301
