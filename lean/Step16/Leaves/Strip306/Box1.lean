module

public import Step16.CountPlacement.Strip306

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip306

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨6, (51/140), (307/840), 0, (95196247/10000000000), (9631268757/5000000000), (32000000000000000000000/404513287836101128321959), 2⟩],
   [⟨6, (51/140), (307/840), (1/2), (5099785751/10000000000), (9631268757/5000000000), (137000000000000000000000/404513287836101128321959), 3⟩],
   (47791109361572823617/54607494045870000000)⟩

theorem checked5 : input5.check 16 strip306Cell5 strip306Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip306Box1.domain 16)
  | 5 => some ⟨strip306Cell5, input5.certify checked5⟩
  | _ => none

theorem covers1 : strip306Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip306
