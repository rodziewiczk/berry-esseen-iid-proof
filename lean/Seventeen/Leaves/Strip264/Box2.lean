module

public import Seventeen.CountPlacement.Strip264

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip264

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input17 : CountLeafInput :=
  ⟨(47/64),
   [1],
   [⟨6, (11/35), (53/168), (-1/2), (-4449964579/10000000000), (3832057611/2000000000), (359375000000000000000/5029575615200286519579), 2⟩],
   [⟨6, (11/35), (53/168), (-1/4), (-1708483863/10000000000), (3832057611/2000000000), (1015625000000000000000/5029575615200286519579), 3⟩],
   (82906796875/102130768498)⟩

theorem checked17 : input17.check 17 strip264Cell17 strip264Box2.domain := by decide +kernel

def input18 : CountLeafInput :=
  ⟨(47/64),
   [],
   [⟨6, (11/35), (53/168), (-1/4), (-1708483863/10000000000), (3832057611/2000000000), (1015625000000000000000/5029575615200286519579), 3⟩],
   [⟨6, (11/35), (53/168), 0, (958380569/10000000000), (3832057611/2000000000), (1671875000000000000000/5029575615200286519579), 3⟩],
   (200721718750/153196152747)⟩

theorem checked18 : input18.check 17 strip264Cell18 strip264Box2.domain := by decide +kernel

def input19 : CountLeafInput :=
  ⟨(47/64),
   [],
   [⟨6, (11/35), (53/168), 0, (958380569/10000000000), (3832057611/2000000000), (1671875000000000000000/5029575615200286519579), 3⟩],
   [⟨6, (11/35), (53/168), (1/2), (2952620591/5000000000), (3832057611/2000000000), (2984375000000000000000/5029575615200286519579), 4⟩],
   (137214435623190951767/98045537758080000000)⟩

theorem checked19 : input19.check 17 strip264Cell19 strip264Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip264Box2.domain 17)
  | 17 => some ⟨strip264Cell17, input17.certify checked17⟩
  | 18 => some ⟨strip264Cell18, input18.certify checked18⟩
  | 19 => some ⟨strip264Cell19, input19.certify checked19⟩
  | _ => none

theorem covers2 : strip264Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip264
