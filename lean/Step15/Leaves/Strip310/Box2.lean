module

public import Step15.CountPlacement.Strip310

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip310

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨(49/64),
   [(3/2)],
   [⟨6, (31/84), (311/840), (-1/2), (-4836697513/10000000000), (9350705483/5000000000), (-937500000000000000000/32727469189638525929263), 2⟩],
   [⟨6, (31/84), (311/840), 0, (88043779/2000000000), (9350705483/5000000000), (976562500000000000000/4090933649553087122667), 3⟩],
   (3267400500000/3964122469687)⟩

theorem checked5 : input5.check 15 strip310Cell5 strip310Box2.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨6, (31/84), (311/840), 0, (88043779/2000000000), (9350705483/5000000000), (976562500000000000000/4090933649553087122667), 3⟩],
   [⟨6, (31/84), (311/840), (1/2), (5382201119/10000000000), (9350705483/5000000000), (2070312500000000000000/4090933649553087122667), 4⟩],
   (434698333438055933673/495515308710875000000)⟩

theorem checked6 : input6.check 15 strip310Cell6 strip310Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip310Box2.domain 15)
  | 5 => some ⟨strip310Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip310Cell6, input6.certify checked6⟩
  | _ => none

theorem covers2 : strip310Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip310
