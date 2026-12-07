module

public import Seventeen.CountPlacement.Strip278

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip278

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input33 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨6, (139/420), (93/280), (-1/2), (-4822172281/10000000000), (3883816501/2000000000), (-640625000000000000000/8495848594164219975533), 2⟩],
   [⟨6, (139/420), (93/280), 0, (408671023/10000000000), (3883816501/2000000000), (1375000000000000000000/7551865418640123762391), 3⟩],
   (8220863437500/11487153041671)⟩

theorem checked33 : input33.check 17 strip278Cell33 strip278Box2.domain := by decide +kernel

def input34 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨6, (139/420), (93/280), 0, (408671023/10000000000), (3883816501/2000000000), (1375000000000000000000/7551865418640123762391), 3⟩],
   [⟨6, (139/420), (93/280), (1/2), (5392257619/10000000000), (3883816501/2000000000), (29875000000000000000000/67966788767761113861519), 3⟩],
   (123120595897255312587/114871530416710000000)⟩

theorem checked34 : input34.check 17 strip278Cell34 strip278Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip278Box2.domain 17)
  | 33 => some ⟨strip278Cell33, input33.certify checked33⟩
  | 34 => some ⟨strip278Cell34, input34.certify checked34⟩
  | _ => none

theorem covers2 : strip278Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip278
