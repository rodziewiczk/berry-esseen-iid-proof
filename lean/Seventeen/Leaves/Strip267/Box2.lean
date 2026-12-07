module

public import Seventeen.CountPlacement.Strip267

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip267

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input33 : CountLeafInput :=
  ⟨(3/4),
   [(7/4)],
   [⟨6, (89/280), (67/210), (-1/2), (-4548192211/10000000000), (1921810607/1000000000), (1000000000000000000000/25223764218489755070369), 2⟩],
   [⟨6, (89/280), (67/210), 0, (25656961/312500000), (1921810607/1000000000), (7562500000000000000000/25223764218489755070369), 3⟩],
   (46637255000000/39577379362907)⟩

theorem checked33 : input33.check 17 strip267Cell33 strip267Box2.domain := by decide +kernel

def input34 : CountLeafInput :=
  ⟨(3/4),
   [],
   [⟨6, (89/280), (67/210), 0, (25656961/312500000), (1921810607/1000000000), (7562500000000000000000/25223764218489755070369), 3⟩],
   [⟨6, (89/280), (67/210), (1/2), (5776004551/10000000000), (1921810607/1000000000), (14125000000000000000000/25223764218489755070369), 4⟩],
   (128218895135451041621/98943448407267500000)⟩

theorem checked34 : input34.check 17 strip267Cell34 strip267Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip267Box2.domain 17)
  | 33 => some ⟨strip267Cell33, input33.certify checked33⟩
  | 34 => some ⟨strip267Cell34, input34.certify checked34⟩
  | _ => none

theorem covers2 : strip267Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip267
