module

public import Step15.CountPlacement.Strip331

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip331

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input4 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨6, (331/840), (221/560), 0, 0, (18930129653/10000000000), (976562500000000000/23005365901632353701), 2⟩, ⟨6, (221/560), (83/210), 0, 0, (3787016847/2000000000), (156250000000000000000/4142049676622088487641), 2⟩],
   [⟨6, (331/840), (83/210), (1/2), (2503497251/5000000000), (3787016847/2000000000), (1250000000000000000000/4142049676622088487641), 3⟩],
   (1393900318529635266/1837643928479453125)⟩

theorem checked4 : input4.check 15 strip331Cell4 strip331Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip331Box2.domain 15)
  | 4 => some ⟨strip331Cell4, input4.certify checked4⟩
  | _ => none

theorem covers2 : strip331Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip331
