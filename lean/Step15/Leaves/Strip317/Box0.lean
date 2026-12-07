module

public import Step15.CountPlacement.Strip317

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip317

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨5, (317/840), (127/336), 0, 0, (18779384571/10000000000), (-7812500000000000000000/21909281997838601425409), 2⟩, ⟨5, (127/336), (53/140), 0, 0, (3757034219/2000000000), (-593750000000000000000/1643702470663395183671), 2⟩],
   [⟨5, (317/840), (53/140), (1/2), (510083453/1000000000), (3757034219/2000000000), (-156250000000000000000/1643702470663395183671), 2⟩],
   (-1032328174833470101875988493809645053303420674278929/1751876257913725746534423828125000000000000000000000)⟩

theorem checked0 : input0.check 15 strip317Cell0 strip317Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip317Box0.domain 15)
  | 0 => some ⟨strip317Cell0, input0.certify checked0⟩
  | _ => none

theorem covers0 : strip317Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip317
