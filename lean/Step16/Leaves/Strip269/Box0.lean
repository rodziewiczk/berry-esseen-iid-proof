module

public import Step16.CountPlacement.Strip269

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip269

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(73/64),
   [0],
   [⟨4, (269/840), (9/28), (1/4), (790293591/2500000000), (18680995473/10000000000), (-3906250000/8172935519), 3⟩],
   [⟨4, (269/840), (9/28), (1/2), (5792946691/10000000000), (18680995473/10000000000), (-2812500000/8172935519), 3⟩],
   (-67158187203183306331769710113387153803/63844458907865853376953125000000000000)⟩

theorem checked0 : input0.check 16 strip269Cell0 strip269Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨5, (269/840), (9/28), (-1/2), (-121999751/250000000), (18680995473/10000000000), (-2812500000/8172935519), 3⟩],
   [⟨5, (269/840), (9/28), 0, (67426809/10000000000), (18680995473/10000000000), (-625000000/8172935519), 2⟩],
   (-126474788888357270263749/204302268505170730806250)⟩

theorem checked1 : input1.check 16 strip269Cell1 strip269Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip269Box0.domain 16)
  | 0 => some ⟨strip269Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip269Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip269Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip269
