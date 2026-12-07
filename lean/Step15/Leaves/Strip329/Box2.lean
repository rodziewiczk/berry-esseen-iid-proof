module

public import Step15.CountPlacement.Strip329

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip329

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨6, (47/120), (11/28), 0, (20473101/10000000000), (18915089539/10000000000), (78125000000000000000/1379225279044352398659), 2⟩],
   [⟨6, (47/120), (11/28), (1/2), (628584951/1250000000), (18915089539/10000000000), (1328125000000000000000/4137675837133057195977), 3⟩],
   (2011428282412081611/2616795938385156250)⟩

theorem checked5 : input5.check 15 strip329Cell5 strip329Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip329Box2.domain 15)
  | 5 => some ⟨strip329Cell5, input5.certify checked5⟩
  | _ => none

theorem covers2 : strip329Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip329
