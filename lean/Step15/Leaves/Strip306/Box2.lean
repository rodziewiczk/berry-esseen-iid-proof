module

public import Step15.CountPlacement.Strip306

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip306

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input8 : CountLeafInput :=
  ⟨(3/4),
   [(3/2)],
   [⟨6, (51/140), (307/840), (-1/2), (-1188572521/2500000000), (74603487/40000000), (39062500000000000000/4079878195595497768557), 2⟩],
   [⟨6, (51/140), (307/840), 0, (5654473/100000000), (74603487/40000000), (1132812500000000000000/4079878195595497768557), 3⟩],
   (39475909103200387153/43685995236696000000)⟩

theorem checked8 : input8.check 15 strip306Cell8 strip306Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip306Box2.domain 15)
  | 8 => some ⟨strip306Cell8, input8.certify checked8⟩
  | _ => none

theorem covers2 : strip306Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip306
