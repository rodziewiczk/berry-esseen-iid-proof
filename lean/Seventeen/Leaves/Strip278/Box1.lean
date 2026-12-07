module

public import Seventeen.CountPlacement.Strip278

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip278

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input31 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨6, (139/420), (93/280), (-3/4), (-1855409873/2500000000), (3883816501/2000000000), (-1734375000000000000000/8495848594164219975533), 2⟩],
   [⟨6, (139/420), (93/280), (-1/2), (-4822172281/10000000000), (3883816501/2000000000), (-640625000000000000000/8495848594164219975533), 2⟩],
   (-29266476151245709771700668952633697359/132328399059155161285800000000000000000)⟩

theorem checked31 : input31.check 17 strip278Cell31 strip278Box1.domain := by decide +kernel

def input32 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨6, (139/420), (93/280), (-1/2), (-4822172281/10000000000), (3883816501/2000000000), (-640625000000000000000/8495848594164219975533), 2⟩],
   [⟨6, (139/420), (93/280), 0, (408671023/10000000000), (3883816501/2000000000), (1375000000000000000000/7551865418640123762391), 3⟩],
   (76273953542199533043/229743060833420000000)⟩

theorem checked32 : input32.check 17 strip278Cell32 strip278Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip278Box1.domain 17)
  | 31 => some ⟨strip278Cell31, input31.certify checked31⟩
  | 32 => some ⟨strip278Cell32, input32.certify checked32⟩
  | _ => none

theorem covers1 : strip278Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip278
