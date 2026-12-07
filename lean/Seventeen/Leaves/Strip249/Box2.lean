module

public import Seventeen.CountPlacement.Strip249

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip249

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input6 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨5, (83/280), (25/84), 0, (52106231/2500000000), (18851294789/10000000000), (-3125000000000000000000/98969297633699402269437), 2⟩],
   [⟨5, (83/280), (25/84), (1/2), (1311479469/2500000000), (18851294789/10000000000), (9250000000000000000000/39587719062147884153757), 3⟩],
   (428871250000/444476868917)⟩

theorem checked6 : input6.check 17 strip249Cell6 strip249Box2.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(43/64),
   [1],
   [⟨6, (83/280), (25/84), (-1/2), (-1887211381/5000000000), (18851294789/10000000000), (9250000000000000000000/39587719062147884153757), 3⟩],
   [⟨6, (83/280), (25/84), 0, (1836614277/10000000000), (18851294789/10000000000), (19750000000000000000000/39587719062147884153757), 3⟩],
   (2755023443084860269/2222384344585000000)⟩

theorem checked7 : input7.check 17 strip249Cell7 strip249Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip249Box2.domain 17)
  | 6 => some ⟨strip249Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip249Cell7, input7.certify checked7⟩
  | _ => none

theorem covers2 : strip249Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip249
