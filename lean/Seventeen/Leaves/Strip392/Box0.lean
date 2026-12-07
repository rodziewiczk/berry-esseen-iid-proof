module

public import Seventeen.CountPlacement.Strip392

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip392

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨8, (7/15), (131/280), (-1/2), (-2546601051/5000000000), (10286442807/5000000000), (-3175000000000000000000/14401019926356008772673), 2⟩],
   [⟨8, (7/15), (157/336), 0, 0, (5142822481/2500000000), (296875000000000000000/10799927211137836678137), 2⟩, ⟨8, (157/336), (131/280), 0, 0, (10286442807/5000000000), (1625000000000000000000/72005099646228377354873), 2⟩],
   (748031250/6984427121)⟩

theorem checked0 : input0.check 17 strip392Cell0 strip392Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨8, (7/15), (157/336), 0, 0, (5142822481/2500000000), (296875000000000000000/10799927211137836678137), 2⟩, ⟨8, (157/336), (131/280), 0, 0, (10286442807/5000000000), (1625000000000000000000/72005099646228377354873), 2⟩],
   [⟨8, (7/15), (131/280), (1/2), (1240333573/2500000000), (10286442807/5000000000), (19125000000000000000000/72005099646228377354873), 3⟩],
   (4380022397115374031/8940066714880000000)⟩

theorem checked1 : input1.check 17 strip392Cell1 strip392Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip392Box0.domain 17)
  | 0 => some ⟨strip392Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip392Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip392Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip392
