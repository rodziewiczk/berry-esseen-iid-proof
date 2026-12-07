module

public import Step15.CountPlacement.Strip283

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip283

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input22 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨5, (283/840), (71/210), 0, (52578593/10000000000), (18321579411/10000000000), (-2500000000000000000000/64125527933956819486219), 2⟩],
   [⟨5, (283/840), (71/210), (1/2), (5095369643/10000000000), (18321579411/10000000000), (312500000000000000000/1335948498906850382043), 3⟩],
   (209448750000000/248348708134763)⟩

theorem checked22 : input22.check 15 strip283Cell22 strip283Box2.domain := by decide +kernel

def input23 : CountLeafInput :=
  ⟨(43/64),
   [1],
   [⟨6, (283/840), (71/210), (-1/2), (-3982782563/10000000000), (18321579411/10000000000), (312500000000000000000/1335948498906850382043), 3⟩],
   [⟨6, (283/840), (71/210), 0, (399570219/2500000000), (18321579411/10000000000), (2031250000000000000000/4007845496720551146129), 4⟩],
   (21130464390723882642/19402242823028359375)⟩

theorem checked23 : input23.check 15 strip283Cell23 strip283Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip283Box2.domain 15)
  | 22 => some ⟨strip283Cell22, input22.certify checked22⟩
  | 23 => some ⟨strip283Cell23, input23.certify checked23⟩
  | _ => none

theorem covers2 : strip283Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip283
