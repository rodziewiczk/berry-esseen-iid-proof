module

public import Step15.CountPlacement.Strip354

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip354

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input3 : CountLeafInput :=
  ⟨(47/64),
   [1],
   [⟨7, (59/140), (71/168), (-1/2), (-2362997939/5000000000), (478290107/250000000), (7812500000000000000/93000854154378010939), 2⟩],
   [⟨7, (59/140), (71/168), 0, (149725219/2500000000), (478290107/250000000), (289062500000000000000/837007687389402098451), 3⟩],
   (10150380058352447221/15732083797074000000)⟩

theorem checked3 : input3.check 15 strip354Cell3 strip354Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip354Box1.domain 15)
  | 3 => some ⟨strip354Cell3, input3.certify checked3⟩
  | _ => none

theorem covers1 : strip354Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip354
