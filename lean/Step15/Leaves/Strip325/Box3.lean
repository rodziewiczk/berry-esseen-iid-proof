module

public import Step15.CountPlacement.Strip325

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip325

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input8 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨6, (65/168), (163/420), 0, (17330137/2000000000), (754947401/400000000), (390625000000000000000/4128618599310344736177), 2⟩],
   [⟨6, (65/168), (163/420), (1/2), (5080496161/10000000000), (754947401/400000000), (1484375000000000000000/4128618599310344736177), 3⟩],
   (30966750198863566353/39191624364453125000)⟩

theorem checked8 : input8.check 15 strip325Cell8 strip325Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip325Box3.domain 15)
  | 8 => some ⟨strip325Cell8, input8.certify checked8⟩
  | _ => none

theorem covers3 : strip325Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step15.Leaves.Strip325
