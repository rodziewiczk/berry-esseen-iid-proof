module

public import Step15.CountPlacement.Strip336

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip336

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input4 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨6, (2/5), (673/1680), 0, 0, (18978357147/10000000000), (-78125000000000000000/16606062501655977794507), 2⟩, ⟨6, (673/1680), (337/840), 0, 0, (2372877397/1250000000), (-50000000000000000000/5315245368962480561771), 2⟩],
   [⟨6, (2/5), (337/840), (1/2), (992904479/2000000000), (2372877397/1250000000), (29296875000000000000/115348206815284034053), 3⟩],
   (287288664128592677/391918358800000000)⟩

theorem checked4 : input4.check 15 strip336Cell4 strip336Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip336Box2.domain 15)
  | 4 => some ⟨strip336Cell4, input4.certify checked4⟩
  | _ => none

theorem covers2 : strip336Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip336
