module

public import Seventeen.CountPlacement.Strip391

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip391

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨8, (391/840), (7/15), (-1/2), (-5093086629/10000000000), (5142416207/2500000000), (-2600000000000000000000/12341798894703020210853), 2⟩],
   [⟨8, (391/840), (261/560), 0, 0, (20568010319/10000000000), (2687500000000000000000/71988036124119489754457), 2⟩, ⟨8, (261/560), (7/15), 0, 0, (5142416207/2500000000), (250000000000000000000/7713624310737423070083), 2⟩],
   (698960400000/5004000135601)⟩

theorem checked0 : input0.check 17 strip391Cell0 strip391Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨8, (391/840), (261/560), 0, 0, (20568010319/10000000000), (2687500000000000000000/71988036124119489754457), 2⟩, ⟨8, (261/560), (7/15), 0, 0, (5142416207/2500000000), (250000000000000000000/7713624310737423070083), 2⟩],
   [⟨8, (391/840), (7/15), (1/2), (2481769221/5000000000), (5142416207/2500000000), (2125000000000000000000/7713624310737423070083), 3⟩],
   (284342329194070203/574908103814453125)⟩

theorem checked1 : input1.check 17 strip391Cell1 strip391Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip391Box0.domain 17)
  | 0 => some ⟨strip391Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip391Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip391Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip391
