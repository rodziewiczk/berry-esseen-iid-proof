module

public import Step15.CountPlacement.Strip328

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip328

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input8 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨6, (41/105), (47/120), 0, (8995337/2500000000), (18904915587/10000000000), (4882812500000000000/73847326521908539863), 2⟩],
   [⟨6, (41/105), (47/120), (1/2), (2520284469/5000000000), (18904915587/10000000000), (24414062500000000000/73847326521908539863), 3⟩],
   (63405139762259640387/81928767376179200000)⟩

theorem checked8 : input8.check 15 strip328Cell8 strip328Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip328Box2.domain 15)
  | 8 => some ⟨strip328Cell8, input8.certify checked8⟩
  | _ => none

theorem covers2 : strip328Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip328
